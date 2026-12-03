import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0638B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR00LLL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(0,3537118876014220),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR00RLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,3537118876014220),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (638,1871,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1871,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR00RRL : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(0,3537118876014220),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) (.branch (2,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done))) .done) .done)

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (638,1871,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (638,1871,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR02L : Box := [(0,4716158501352293),(258209677949038070,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨14121208695934976,[7, 3, 1, 5, 6, 0]⟩,.terminal⟩,⟨⟨4399250523309568,[0, 7, 3, 5]⟩,.terminal⟩,⟨⟨15183370772403200,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨24202338253993216,[7, 3, 1, 5, 4, 6, 0]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14151425792286976,[1, 5, 4, 0, 7, 3]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) (.branch (2,0) .done (.branch (2,1) .done .done)) .done))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR02RRL : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨14121208695934976,[7, 3, 1, 5, 6, 0]⟩,.terminal⟩,⟨⟨4399250523309568,[0, 7, 3, 5]⟩,.terminal⟩,⟨⟨15183370772403200,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨24202338253993216,[7, 3, 1, 5, 4, 6, 0]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14151425792286976,[1, 5, 4, 0, 7, 3]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (638,1885,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR03L : Box := [(0,4716158501352293),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨14121208695934976,[7, 3, 1, 5, 6, 0]⟩,.terminal⟩,⟨⟨4399250523309568,[0, 7, 3, 5]⟩,.terminal⟩,⟨⟨15183370772403200,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨24202338253993216,[7, 3, 1, 5, 4, 6, 0]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14151425792286976,[1, 5, 4, 0, 7, 3]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR03RLL : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨14121208695934976,[7, 3, 1, 5, 6, 0]⟩,.terminal⟩,⟨⟨4399250523309568,[0, 7, 3, 5]⟩,.terminal⟩,⟨⟨15183370772403200,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨24202338253993216,[7, 3, 1, 5, 4, 6, 0]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14151425792286976,[1, 5, 4, 0, 7, 3]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 4, 5, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 11, 4, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (638,1885,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(0,3537118876014220),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR04RL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR04RLL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 1, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(7534522176590839,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR04RRL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 6 true (.side 7 true) (.cut 3 6 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (638,1890,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,3537118876014220),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR05LL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,3537118876014220),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR05LLL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,3537118876014220),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,3537118876014220),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(7534522176590839,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,3537118876014220),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR05LRL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,3537118876014220),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (0,3) .done .done)) .done)))

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,3537118876014220),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR05RL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR05RLL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (638,1890,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1890,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(7534522176590839,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (638,1890,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1890,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR05RRL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)))) .done)

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 5, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (638,1890,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR06LL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR06LLL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(7534522176590839,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 6]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(10611356628042660,14148475504056880),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (638,1890,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR07LL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR07LLL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (638,1890,2,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1890,2,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(7534522176590839,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR07LRL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4, 6]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(10611356628042660,14148475504056880),(13598483966856391,14278408165199210),(4843621399236968,5381801554707742),(4079545190056917,4759469388399736),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (2,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)) .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (638,1890,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,12969435878718806),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR08L : Box := [(11790396253380733,12969435878718806),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

def boxR08LL : Box := [(11790396253380733,12969435878718806),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5, 4, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(11790396253380733,12969435878718806),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR08LRL : Box := [(11790396253380733,12969435878718806),(254672559073023850,256441118511030960),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR08LRL : native3View.lookup (638,1893,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1893,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(11790396253380733,12969435878718806),(256441118511030960,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR08LRR : native3View.lookup (638,1893,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1893,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(11790396253380733,12969435878718806),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (638,1893,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(11790396253380733,12969435878718806),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR09L : Box := [(11790396253380733,12969435878718806),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

def boxR09LL : Box := [(11790396253380733,12969435878718806),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(0,1076360310941548)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 3, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(11790396253380733,12969435878718806),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR09LRL : Box := [(11790396253380733,12969435878718806),(258209677949038070,259978237387045180),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR09LRL : native3View.lookup (638,1893,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1893,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(11790396253380733,12969435878718806),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR09LRR : native3View.lookup (638,1893,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1893,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(11790396253380733,12969435878718806),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (638,1893,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(11790396253380733,12969435878718806),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR10L : Box := [(11790396253380733,12969435878718806),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR10LL : Box := [(11790396253380733,12969435878718806),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(11790396253380733,12969435878718806),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done .done)))

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(11790396253380733,12969435878718806),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(5112711476972355,5381801554707742),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (638,1893,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(12969435878718806,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR11L : Box := [(12969435878718806,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR11LL : Box := [(12969435878718806,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

def boxR11LLL : Box := [(12969435878718806,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(0,1076360310941548)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5, 4, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(12969435878718806,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR11LLR : native3View.lookup (638,1895,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1895,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(12969435878718806,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(12969435878718806,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (638,1895,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(12969435878718806,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR12L : Box := [(12969435878718806,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR12LL : Box := [(12969435878718806,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

def boxR12LLL : Box := [(12969435878718806,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(0,1076360310941548)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(12969435878718806,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR12LLR : native3View.lookup (638,1895,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1895,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(12969435878718806,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(12969435878718806,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (638,1895,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 1, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done))

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 6 true (.side 7 true) (.cut 3 6 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (2,0) (.branch (1,1) (.branch (1,3) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done .done)))) .done) .done) .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (638,1896,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR14LL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

def boxR14LLL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(0,1076360310941548)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 3, 1, 5, 4, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR14LLR : native3View.lookup (638,1896,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1896,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR14LRL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5, 6]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR14LRR : native3View.lookup (638,1896,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1896,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR14RL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 1, 11, 5, 4, 6, 12]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR14RRL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 5, 6]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(4843621399236968,5381801554707742),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 5, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (638,1896,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15LL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,3537118876014220),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15LRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15LRL : native3View.lookup (638,1900,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1900,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15RL : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(0,3537118876014220),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15RRL : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15RRL : native3View.lookup (638,1900,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1900,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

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

theorem source_R15 : hybridView.lookup (638,1900,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0638B005
