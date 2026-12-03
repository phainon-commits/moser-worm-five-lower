import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0638B012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,2152720621883097)]

def boxR00L : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 8, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(0,5439393586742556),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨35361044092435712,[1, 5, 4, 6, 12, 0, 9, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14337390604348416,[6, 0, 9, 7, 10, 3, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9480475119075328,[5, 0, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7914889699991296,[0, 9, 7, 3, 5]⟩,.terminal⟩,⟨⟨4963794522077184,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (638,2875,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(0,4716158501352293),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR01LLL : native3View.lookup (638,2901,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR01LLR : native3View.lookup (638,2901,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,4716158501352293),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR01LRL : native3View.lookup (638,2901,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (638,2901,3,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,3,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 0 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨8458155495347456,[7, 1, 11, 5, 6, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27390720774576640,[5, 6, 0, 9, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16508731277154816,[11, 5, 6, 12, 0, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19699986490849024,[7, 1, 5, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (638,2901,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(0,4716158501352293),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR02LLL : native3View.lookup (638,2901,4,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,4,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR02LLR : native3View.lookup (638,2901,5,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,5,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 0 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(0,4716158501352293),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR02LRL : native3View.lookup (638,2901,6,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,6,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR02LRR : native3View.lookup (638,2901,7,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,7,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 0 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨8458155495347456,[7, 1, 11, 5, 6, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27390720774576640,[5, 6, 0, 9, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16508731277154816,[11, 5, 6, 12, 0, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19699986490849024,[7, 1, 5, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (638,2901,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03LLL : Box := [(0,4716158501352293),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03LLL : native3View.lookup (638,2901,8,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,8,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03LLR : native3View.lookup (638,2901,9,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,9,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 0 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(0,4716158501352293),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03LRL : native3View.lookup (638,2901,10,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,10,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (638,2901,11,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,11,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 0 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨8458155495347456,[7, 1, 11, 5, 6, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27390720774576640,[5, 6, 0, 9, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16508731277154816,[11, 5, 6, 12, 0, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19699986490849024,[7, 1, 5, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (638,2901,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04LLL : Box := [(0,4716158501352293),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04LLL : native3View.lookup (638,2901,12,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,12,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04LLR : native3View.lookup (638,2901,13,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,13,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 0 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(0,4716158501352293),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04LRL : native3View.lookup (638,2901,14,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,14,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (638,2901,15,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2901,15,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 0 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨8458155495347456,[7, 1, 11, 5, 6, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27390720774576640,[5, 6, 0, 9, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16508731277154816,[11, 5, 6, 12, 0, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19699986490849024,[7, 1, 5, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (638,2901,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨6253409340893440,[2, 3, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15592517946255616,[1, 11, 5, 4, 6, 12, 0, 9, 7]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨33770778911593728,[1, 11, 5, 4, 6, 12, 0, 9, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 3 6 true (.side 10 true) .terminal .terminal))⟩,⟨⟨91284342341888,[2, 3, 1, 5, 6, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨14732177338648576,[5, 12, 0, 9, 7, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1617426158194688,[2, 3, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done (.branch (2,3) (.branch (1,1) .done .done) .done)) .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05LRL : native3View.lookup (638,2906,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2906,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR05LRR : native3View.lookup (638,2906,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2906,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨6253409340893440,[2, 3, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15592517946255616,[1, 11, 5, 4, 6, 12, 0, 9, 7]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨33770778911593728,[1, 11, 5, 4, 6, 12, 0, 9, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 3 6 true (.side 10 true) .terminal .terminal))⟩,⟨⟨91284342341888,[2, 3, 1, 5, 6, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨14732177338648576,[5, 12, 0, 9, 7, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1617426158194688,[2, 3, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (638,2906,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨6253409340893440,[2, 3, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15592517946255616,[1, 11, 5, 4, 6, 12, 0, 9, 7]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨33770778911593728,[1, 11, 5, 4, 6, 12, 0, 9, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 3 6 true (.side 10 true) .terminal .terminal))⟩,⟨⟨91284342341888,[2, 3, 1, 5, 6, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨14732177338648576,[5, 12, 0, 9, 7, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1617426158194688,[2, 3, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done (.branch (2,3) (.branch (1,1) .done .done) .done)) .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06LRL : native3View.lookup (638,2906,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2906,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (638,2906,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2906,3,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨6253409340893440,[2, 3, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15592517946255616,[1, 11, 5, 4, 6, 12, 0, 9, 7]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨33770778911593728,[1, 11, 5, 4, 6, 12, 0, 9, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 3 6 true (.side 10 true) .terminal .terminal))⟩,⟨⟨91284342341888,[2, 3, 1, 5, 6, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨14732177338648576,[5, 12, 0, 9, 7, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1617426158194688,[2, 3, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (638,2906,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR07L : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR07LL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR07LLL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07LLR : native3View.lookup (638,2910,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2910,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR07LRL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07LRR : native3View.lookup (638,2910,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2910,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR07RL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR07RLL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07RLR : native3View.lookup (638,2910,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2910,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR07RRL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

theorem exactR07RRR : native3View.lookup (638,2910,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2910,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (638,2910,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR08L : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR08LL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR08LRL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(10878787173485113,13598483966856391),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR08RL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR08RRL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(10878787173485113,13598483966856391),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 5, 4]⟩,.terminal⟩] .done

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

theorem source_R08 : hybridView.lookup (638,2910,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR09L : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR09LL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR09LLL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

theorem exactR09LLR : native3View.lookup (638,2910,4,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2910,4,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR09LRL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

theorem exactR09LRR : native3View.lookup (638,2910,5,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2910,5,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR09RL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR09RLL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

theorem exactR09RLR : native3View.lookup (638,2910,6,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2910,6,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR09RRL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

theorem exactR09RRR : native3View.lookup (638,2910,7,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2910,7,0),boxR09RRR,exactR09RRR,hit⟩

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

theorem source_R09 : hybridView.lookup (638,2910,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR10L : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR10LL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR10LLL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(10878787173485113,13598483966856391),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR10RL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def boxR10RLL : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(10878787173485113,13598483966856391),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(12916323731298582,17221764975064777),(10878787173485113,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4]⟩,.terminal⟩] .done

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

theorem source_R10 : hybridView.lookup (638,2910,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 3, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (638,2914,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR12LL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 3, 1, 11, 5, 4, 6]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 5, 4, 6, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR12RL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 3, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (638,2914,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR13LL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 3, 5, 6]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,3537118876014220),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 3, 5, 6, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR13LRR : native3View.lookup (638,2914,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2914,0,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR13RL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 3, 5, 4, 6]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 6]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (638,2914,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR14LL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 1, 5, 4, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14LRL : native3View.lookup (638,2914,1,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2914,1,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR14RL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 3, 5, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (638,2914,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2914,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (638,2914,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2914,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (638,2914,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR15LL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR15LRL : native3View.lookup (638,2914,4,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2914,4,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR15RL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 3, 11, 5, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (638,2914,5,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2914,5,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 11, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (638,2914,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0638B012
