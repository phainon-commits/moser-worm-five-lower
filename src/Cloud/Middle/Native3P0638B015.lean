import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0638B015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨32559901679190016,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨32559487618648320,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨6938204740089600,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR00RLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 4 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR00RRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (638,3050,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(0,4305441243766194)]

def boxR01L : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨57363258796771072,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1038533574027264,[1, 5, 4, 0, 2, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6124945697573376,[5, 6, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3888663229845760,[3, 1, 11, 5, 6, 0, 9, 7]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2214450273950464,[7, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1427742465760000,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(0,4305441243766194)]

def boxR01RL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(0,4305441243766194)]

def boxR01RLL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (638,3248,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3248,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(0,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨57363258796771072,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1038533574027264,[1, 5, 4, 0, 2, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6124945697573376,[5, 6, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3888663229845760,[3, 1, 11, 5, 6, 0, 9, 7]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2214450273950464,[7, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1427742465760000,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(0,4305441243766194)]

def boxR01RRL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (638,3248,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3248,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(0,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨57363258796771072,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1038533574027264,[1, 5, 4, 0, 2, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6124945697573376,[5, 6, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3888663229845760,[3, 1, 11, 5, 6, 0, 9, 7]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2214450273950464,[7, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1427742465760000,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (638,3248,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR02LL : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR02LLL : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR02LLL : native3View.lookup (638,3250,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3250,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(0,7074237752028440),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 4 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 3, 1]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR02RL : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR02RLL : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR02RLL : native3View.lookup (638,3250,1,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3250,1,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(0,7074237752028440),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (638,3250,2,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3250,2,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 3, 1]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (638,3250,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03RLL : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR03RLL : native3View.lookup (638,3250,3,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3250,3,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 3, 1]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (638,3250,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04LL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04LLL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04LLL : native3View.lookup (638,3251,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3251,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04LRL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04LRL : native3View.lookup (638,3251,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3251,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (638,3251,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05LLL : native3View.lookup (638,3251,2,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3251,2,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05LRL : native3View.lookup (638,3251,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3251,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05RL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05RLL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05RLL : native3View.lookup (638,3251,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3251,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05RRL : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4, 5, 6]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(0,4716158501352293),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (638,3251,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(261746796825052290,265283915701066510),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(261746796825052290,265283915701066510),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨35680305867342592,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨24852268827972864,[0, 7, 3, 1, 5]⟩,.terminal⟩,⟨⟨11525019342612480,[5, 0, 2, 7, 3, 1]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(261746796825052290,265283915701066510),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(261746796825052290,265283915701066510),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨35680305867342592,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨24852268827972864,[0, 7, 3, 1, 5]⟩,.terminal⟩,⟨⟨11525019342612480,[5, 0, 2, 7, 3, 1]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,9432317002704587),(261746796825052290,265283915701066510),(0,7074237752028440),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (638,3253,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨35680305867342592,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨24852268827972864,[0, 7, 3, 1, 5]⟩,.terminal⟩,⟨⟨11525019342612480,[5, 0, 2, 7, 3, 1]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨35680305867342592,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨24852268827972864,[0, 7, 3, 1, 5]⟩,.terminal⟩,⟨⟨11525019342612480,[5, 0, 2, 7, 3, 1]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(4716158501352293,9432317002704587),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (638,3253,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(5439393586742556,10878787173485113),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨48803044151351296,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨741323767077120,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6205218531250944,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1314508585950720,[6, 0, 9, 7, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7928302081267200,[1, 11, 5, 6, 0, 9, 7]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2465777749871872,[7, 1, 11, 5, 6, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4599419171158784,[5, 4, 0, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08RL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨48803044151351296,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨741323767077120,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6205218531250944,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1314508585950720,[6, 0, 9, 7, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7928302081267200,[1, 11, 5, 6, 0, 9, 7]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2465777749871872,[7, 1, 11, 5, 6, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4599419171158784,[5, 4, 0, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08RRL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(0,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR08RRL : native3View.lookup (638,3256,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3256,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨48803044151351296,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨741323767077120,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6205218531250944,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1314508585950720,[6, 0, 9, 7, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7928302081267200,[1, 11, 5, 6, 0, 9, 7]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2465777749871872,[7, 1, 11, 5, 6, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4599419171158784,[5, 4, 0, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (638,3256,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨48803044151351296,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨741323767077120,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6205218531250944,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1314508585950720,[6, 0, 9, 7, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7928302081267200,[1, 11, 5, 6, 0, 9, 7]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2465777749871872,[7, 1, 11, 5, 6, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4599419171158784,[5, 4, 0, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR09RL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨48803044151351296,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨741323767077120,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6205218531250944,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1314508585950720,[6, 0, 9, 7, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7928302081267200,[1, 11, 5, 6, 0, 9, 7]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2465777749871872,[7, 1, 11, 5, 6, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4599419171158784,[5, 4, 0, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR09RRL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR09RRL : native3View.lookup (638,3256,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3256,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨48803044151351296,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨741323767077120,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6205218531250944,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1314508585950720,[6, 0, 9, 7, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7928302081267200,[1, 11, 5, 6, 0, 9, 7]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2465777749871872,[7, 1, 11, 5, 6, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4599419171158784,[5, 4, 0, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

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

theorem source_R09 : hybridView.lookup (638,3256,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10L : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(5439393586742556,10878787173485113),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨48803044151351296,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨741323767077120,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6205218531250944,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1314508585950720,[6, 0, 9, 7, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7928302081267200,[1, 11, 5, 6, 0, 9, 7]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2465777749871872,[7, 1, 11, 5, 6, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4599419171158784,[5, 4, 0, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10RL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨48803044151351296,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨741323767077120,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6205218531250944,[4, 0, 2, 7, 3, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1314508585950720,[6, 0, 9, 7, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7928302081267200,[1, 11, 5, 6, 0, 9, 7]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2465777749871872,[7, 1, 11, 5, 6, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4599419171158784,[5, 4, 0, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (638,3256,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR11L : Box := [(0,9432317002704587),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨40989173229219840,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨31068420808708096,[7, 1, 11, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,9432317002704587),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (0,0) .done (.branch (0,1) .done .done)) .done))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (638,3298,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR12L : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨40989173229219840,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨31068420808708096,[7, 1, 11, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR12RL : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR12RLL : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR12RRL : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR12RRR : native3View.lookup (638,3298,0,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3298,0,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (638,3298,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR13L : Box := [(0,9432317002704587),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR13LL : Box := [(0,9432317002704587),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨40989173229219840,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨31068420808708096,[7, 1, 11, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,9432317002704587),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR13LRL : Box := [(0,9432317002704587),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR13LRL : native3View.lookup (638,3298,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3298,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,9432317002704587),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 4 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 11, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (638,3298,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR14L : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR14LL : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨40989173229219840,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨31068420808708096,[7, 1, 11, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR14LRL : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR14LRL : native3View.lookup (638,3298,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3298,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR14LRR : native3View.lookup (638,3298,3,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3298,3,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR14RL : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨40989173229219840,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨31068420808708096,[7, 1, 11, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR14RRL : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR14RRL : native3View.lookup (638,3298,4,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3298,4,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(9432317002704587,18864634005409174),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR14RRR : native3View.lookup (638,3298,5,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3298,5,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (638,3298,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388)]

def boxR15L : Box := [(0,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(10878787173485113,16318180760227669),(0,4305441243766194),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388)]

def boxR15LL : Box := [(0,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(10878787173485113,16318180760227669),(0,4305441243766194),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR15LLL : Box := [(0,9432317002704587),(261746796825052290,268821034577080730),(0,14148475504056880),(10878787173485113,16318180760227669),(0,4305441243766194),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

theorem exactR15LLL : native3View.lookup (638,3308,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3308,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(10878787173485113,16318180760227669),(0,4305441243766194),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 0 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(10878787173485113,16318180760227669),(0,4305441243766194),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (638,3308,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0638B015
