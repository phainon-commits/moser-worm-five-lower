import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0636B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 1, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 3, 1, 4, 5, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 1, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RRL : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00RRL : native3View.lookup (636,438,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(636,438,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(4716158501352293,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (636,438,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 4, 5, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RLL : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR01RLL : native3View.lookup (636,438,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(636,438,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(4716158501352293,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (636,438,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LL : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LLL : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LLL : native3View.lookup (636,438,2,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(636,438,2,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(4716158501352293,9432317002704587),(261746796825052290,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 8, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (636,438,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨35291055828673024,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨18535423842225664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨18231114367029248,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (636,443,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨35291055828673024,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨18535423842225664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨18231114367029248,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 11, 4, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (636,443,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(636,443,0,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (636,443,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨35291055828673024,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨18535423842225664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨18231114367029248,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RLL : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 5, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (636,443,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨35291055828673024,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨18535423842225664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨18231114367029248,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RLL : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR06RLR : native3View.lookup (636,443,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(636,443,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 5, 4]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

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

theorem source_R06 : hybridView.lookup (636,443,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨35291055828673024,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨18535423842225664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨18231114367029248,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RLL : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 11, 5, 4, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RRL : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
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

theorem source_R07 : hybridView.lookup (636,443,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(254672559073023850,256441118511030960),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(14958332363542030,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(-1076360310941549,0)]

def boxR08L : Box := [(0,4716158501352293),(254672559073023850,256441118511030960),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(254672559073023850,256441118511030960),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(0,2719696793371278),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 5, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (636,526,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 4, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LRL : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09LRR : native3View.lookup (636,533,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(636,533,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨64031287293700096,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨8026306744227840,[0, 2, 10, 3, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (636,533,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 4, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10LRR : native3View.lookup (636,533,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(636,533,1,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨64031287293700096,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨8026306744227840,[0, 2, 10, 3, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (636,533,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LLL : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 6]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 4, 6]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(0,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨64031287293700096,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨8026306744227840,[0, 2, 10, 3, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (636,533,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(254672559073023850,261746796825052290),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(0,4716158501352293),(254672559073023850,261746796825052290),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 1, 4, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,4716158501352293),(254672559073023850,261746796825052290),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨59355587378185216,[5, 0, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨12702006659742720,[4, 0, 9, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (636,542,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(226375608064910089,254672559073023850),(7074237752028440,10611356628042660),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 5, 4]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,9432317002704587),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (1,0) .done .done)) .done))

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (636,546,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 4, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨59355587378185216,[5, 0, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨12702006659742720,[4, 0, 9, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (636,553,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15LL : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 4, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15LRL : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR15LRR : native3View.lookup (636,629,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(636,629,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,9432317002704587),(226375608064910089,240524083568966969),(0,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨56669507997622016,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨7407405581113088,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨7980680459192832,[4, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (636,629,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0636B001
