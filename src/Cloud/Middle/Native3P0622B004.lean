import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0622B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨25170489200433152,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨11180718431624448,[0, 7, 3, 1, 5]⟩,.terminal⟩,⟨⟨17748925275568640,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨16079424606529536,[7, 3, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1878036523772160,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(4716158501352293,9432317002704587),(261746796825052290,263515356263059400),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (622,966,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR01LL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR01LLL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR01LRL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (622,969,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR02LL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR02LLL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02LLL : native3View.lookup (622,969,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,969,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def boxR02LRL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02LRL : native3View.lookup (622,969,1,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,969,1,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (622,969,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,18864634005409174),(261746796825052290,265283915701066510),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨47627554397175808,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨23331198436350720,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1098841204401408,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (622,971,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,18864634005409174),(261746796825052290,265283915701066510),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨47627554397175808,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨23331198436350720,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1098841204401408,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 3, 1, 4, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (622,971,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨47627554397175808,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨23331198436350720,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1098841204401408,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RL : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 1, 11, 4, 5, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (622,971,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨47627554397175808,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨23331198436350720,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨1098841204401408,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (0,3) .done .done)) .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (622,971,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR07LL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR07LLL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (622,975,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,975,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR07LRL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07LRL : native3View.lookup (622,975,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,975,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RLL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07RLL : native3View.lookup (622,975,2,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,975,2,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4, 5, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,3) .done (.branch (1,3) .done .done))

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RRL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07RRL : native3View.lookup (622,975,3,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,975,3,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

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

theorem source_R07 : hybridView.lookup (622,975,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done)))

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (622,975,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 4, 12]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (2,1) (.branch (0,3) .done (.branch (1,0) (.branch (2,3) .done .done) .done)) .done) .done)))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 5, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (622,975,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(16318180760227669,21757574346970226),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(16318180760227669,19037877553598947),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(16318180760227669,19037877553598947),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(16318180760227669,19037877553598947),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LRL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(16318180760227669,19037877553598947),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(16318180760227669,19037877553598947),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 4, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (622,975,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 4, 5, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,0) (.branch (2,0) .done .done) .done))

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 4, 5, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (622,975,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR12L : Box := [(9432317002704587,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR12LL : Box := [(9432317002704587,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR12LLL : Box := [(9432317002704587,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR12LLL : native3View.lookup (622,978,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,978,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(9432317002704587,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR12LLR : native3View.lookup (622,978,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,978,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 4 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨28267756780637952,[9, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3891199182972160,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨3384380319475712,[3, 1, 4, 12, 0, 9, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13241150137180160,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3984804705618432,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18662861712130560,[1, 5, 6, 12, 0, 9, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨625441199912960,[12, 0, 9, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (2,0) .done (.branch (2,3) .done (.branch (2,1) (.branch (0,0) .done .done) .done))) .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨28267756780637952,[9, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3891199182972160,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨3384380319475712,[3, 1, 4, 12, 0, 9, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13241150137180160,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3984804705618432,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18662861712130560,[1, 5, 6, 12, 0, 9, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨625441199912960,[12, 0, 9, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (622,978,0,0) = some boxR12 := by native_decide
end FifthStrict.CloudMiddle.Native3P0622B004
