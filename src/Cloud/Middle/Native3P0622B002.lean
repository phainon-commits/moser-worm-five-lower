import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0622B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(11558711371827932,12238635570170752),(4305441243766194,4843621399236968),(0,2719696793371278),(5919981710178516,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(11558711371827932,12238635570170752),(4305441243766194,4843621399236968),(0,2719696793371278),(5919981710178516,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 1, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(11558711371827932,12238635570170752),(4305441243766194,4843621399236968),(0,2719696793371278),(5919981710178516,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(4305441243766194,4843621399236968),(0,2719696793371278),(5919981710178516,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 5, 4, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(10611356628042660,14148475504056880),(11558711371827932,12238635570170752),(4305441243766194,4843621399236968),(0,2719696793371278),(5919981710178516,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (622,799,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(11558711371827932,12238635570170752),(4305441243766194,4843621399236968),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(11558711371827932,12238635570170752),(4305441243766194,4843621399236968),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 1, 5, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(11558711371827932,12238635570170752),(4305441243766194,4843621399236968),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) (.branch (2,1) .done .done) .done) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (622,799,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨904362897380608,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨44591330764845568,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨26561900375701760,[0, 7, 8, 3, 1, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 5, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (622,806,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(0,4305441243766194),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR03LL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(0,4305441243766194),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR03LLL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(0,2152720621883097),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(2152720621883097,4305441243766194),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03LLR : native3View.lookup (622,817,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,817,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(0,4305441243766194),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR03LRL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(0,2152720621883097),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 4 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(0,4305441243766194),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(0,4305441243766194),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(0,4305441243766194),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(0,2152720621883097),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03RRR : native3View.lookup (622,817,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,817,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (622,817,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(0,4305441243766194),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR04LL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(0,4305441243766194),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR04LLL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(0,2152720621883097),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(2152720621883097,4305441243766194),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04LLR : native3View.lookup (622,817,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,817,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 4 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(0,4305441243766194),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR04LRL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(0,2152720621883097),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 4 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(0,4305441243766194),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(0,4305441243766194),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (2,3) (.branch (1,1) (.branch (2,1) (.branch (0,0) .done .done) .done) .done) .done))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(0,4305441243766194),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(0,2152720621883097),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04RRR : native3View.lookup (622,817,3,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,817,3,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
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

theorem source_R04 : hybridView.lookup (622,817,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR05LL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR05LLL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 4, 12]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done))

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR05LRL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05LRL : native3View.lookup (622,817,4,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,817,4,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 4 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RLL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 4 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 4, 12]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (622,817,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR06LL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR06LLL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06LLL : native3View.lookup (622,817,5,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,817,5,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR06LRL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06LRL : native3View.lookup (622,817,6,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,817,6,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RLL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 4, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 4 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06RRL : native3View.lookup (622,817,7,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,817,7,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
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

theorem source_R06 : hybridView.lookup (622,817,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR07LL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 5, 4]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR07LRL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07LRL : native3View.lookup (622,817,8,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,817,8,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 4 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (622,817,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (2,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done) .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LRL : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08LRL : native3View.lookup (622,817,9,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,817,9,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 4 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (622,817,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09RLL : native3View.lookup (622,821,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,821,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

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

theorem source_R09 : hybridView.lookup (622,821,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 4, 12]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 5, 4, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (622,821,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,4305441243766194)]

def boxR11LL : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,2152720621883097)]

def boxR11LLL : Box := [(14148475504056880,15327515129394953),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (622,841,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,841,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,2152720621883097)]

theorem exactR11LLR : native3View.lookup (622,841,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,841,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(2152720621883097,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,2152720621883097)]

def boxR11RLL : Box := [(14148475504056880,15327515129394953),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (622,841,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,841,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (622,841,3,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,841,3,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(14148475504056880,15327515129394953),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (622,841,4,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,841,4,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(2152720621883097,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (622,841,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,4305441243766194)]

def boxR12LL : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,2152720621883097)]

def boxR12LLL : Box := [(14148475504056880,15327515129394953),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (622,841,5,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,841,5,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (622,841,6,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,841,6,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,2152720621883097)]

def boxR12RLL : Box := [(14148475504056880,15327515129394953),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (622,841,7,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,841,7,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (622,841,8,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,841,8,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(14148475504056880,15327515129394953),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (622,841,9,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,841,9,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (622,841,10,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(622,841,10,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (622,841,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def boxR13L : Box := [(14148475504056880,15327515129394953),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨52329280566091008,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12669528346946816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨4565889432514304,[7, 10, 1, 5, 4, 6, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1283636854782976,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1209258837592832,[6, 0, 9, 7, 8, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,0) .done .done))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def boxR13RL : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(0,3537118876014220),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨52329280566091008,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12669528346946816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨4565889432514304,[7, 10, 1, 5, 4, 6, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1283636854782976,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1209258837592832,[6, 0, 9, 7, 8, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (622,842,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,15327515129394953),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def boxR14L : Box := [(14148475504056880,15327515129394953),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def boxR14LL : Box := [(14148475504056880,15327515129394953),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨52329280566091008,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12669528346946816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨4565889432514304,[7, 10, 1, 5, 4, 6, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1283636854782976,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1209258837592832,[6, 0, 9, 7, 8, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(14148475504056880,15327515129394953),(254672559073023850,258209677949038070),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def boxR14LRL : Box := [(14148475504056880,15327515129394953),(254672559073023850,258209677949038070),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 5, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(14148475504056880,15327515129394953),(254672559073023850,258209677949038070),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨52329280566091008,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12669528346946816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨4565889432514304,[7, 10, 1, 5, 4, 6, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1283636854782976,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1209258837592832,[6, 0, 9, 7, 8, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def boxR14RL : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨52329280566091008,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12669528346946816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨4565889432514304,[7, 10, 1, 5, 4, 6, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1283636854782976,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1209258837592832,[6, 0, 9, 7, 8, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def boxR14RRL : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(14148475504056880,15327515129394953),(258209677949038070,261746796825052290),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨52329280566091008,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12669528346946816,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨4565889432514304,[7, 10, 1, 5, 4, 6, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1283636854782976,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1209258837592832,[6, 0, 9, 7, 8, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (622,842,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(15327515129394953,16506554754733027),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def boxR15L : Box := [(15327515129394953,16506554754733027),(254672559073023850,258209677949038070),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def boxR15LL : Box := [(15327515129394953,16506554754733027),(254672559073023850,258209677949038070),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 4, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(15327515129394953,16506554754733027),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨6412263560177152,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34951814781342464,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨30693515696408320,[0, 2, 1, 4, 12]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(15327515129394953,16506554754733027),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def boxR15RL : Box := [(15327515129394953,16506554754733027),(258209677949038070,261746796825052290),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 4, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(15327515129394953,16506554754733027),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-679924198342820,0),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨6412263560177152,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34951814781342464,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨30693515696408320,[0, 2, 1, 4, 12]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (622,846,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0622B002
