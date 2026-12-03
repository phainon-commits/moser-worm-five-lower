import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0894B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR00L : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨45468544774278656,[1, 8, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26589049263649280,[3, 8, 4, 5, 0, 6]⟩,(.cut 3 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (894,1008,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1008,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LRR : native3View.lookup (894,1008,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1008,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR00RL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨45468544774278656,[1, 8, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26589049263649280,[3, 8, 4, 5, 0, 6]⟩,(.cut 3 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR00RRL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00RRL : native3View.lookup (894,1008,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1008,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00RRR : native3View.lookup (894,1008,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1008,3,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (894,1008,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR01L : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR01RL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨45468544774278656,[1, 8, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26589049263649280,[3, 8, 4, 5, 0, 6]⟩,(.cut 3 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR01RRL : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (894,1008,4,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1008,4,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(19037877553598947,21757574346970226),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RRR : native3View.lookup (894,1008,5,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1008,5,0),boxR01RRR,exactR01RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (894,1008,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR02L : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR02LL : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 3, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 3, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (894,1016,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR03L : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR03LL : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR03LLL : Box := [(0,4716158501352293),(374934600857507334,378471719733521554),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨26589049263649280,[6, 3, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨45468544774278656,[1, 8, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (894,1016,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1016,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR03RL : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR03RLL : Box := [(0,4716158501352293),(374934600857507334,378471719733521554),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨26589049263649280,[6, 3, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨45468544774278656,[1, 8, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,4716158501352293),(378471719733521554,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (894,1016,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1016,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (894,1016,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR04L : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR04LL : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 8, 4]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done (.branch (1,0) (.branch (1,1) (.branch (1,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done) .done)) .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(15069044353181679,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 8, 4, 5]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 8, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (894,1016,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(382008838609535774,385545957485549994),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05L : Box := [(0,4716158501352293),(382008838609535774,385545957485549994),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,4716158501352293),(382008838609535774,385545957485549994),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (894,1130,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(382008838609535774,385545957485549994),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR06L : Box := [(0,4716158501352293),(382008838609535774,385545957485549994),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,4716158501352293),(382008838609535774,385545957485549994),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (894,1130,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨29398334780799232,[8, 5, 0, 9, 6, 1]⟩,.terminal⟩,⟨⟨17587676925379328,[8, 5, 0, 6, 10, 1]⟩,.terminal⟩,⟨⟨24218766172235264,[6, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨852816159514112,[5, 0, 9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07RLL : native3View.lookup (894,1280,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR07RLR : native3View.lookup (894,1280,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (894,1280,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (894,1280,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (894,1280,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨29398334780799232,[8, 5, 0, 9, 6, 1]⟩,.terminal⟩,⟨⟨17587676925379328,[8, 5, 0, 6, 10, 1]⟩,.terminal⟩,⟨⟨24218766172235264,[6, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨852816159514112,[5, 0, 9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08LRL : native3View.lookup (894,1280,4,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,4,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR08LRR : native3View.lookup (894,1280,5,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,5,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 7 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨29398334780799232,[8, 5, 0, 9, 6, 1]⟩,.terminal⟩,⟨⟨17587676925379328,[8, 5, 0, 6, 10, 1]⟩,.terminal⟩,⟨⟨24218766172235264,[6, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨852816159514112,[5, 0, 9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (894,1280,6,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,6,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (894,1280,7,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,7,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (894,1280,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨29398334780799232,[8, 5, 0, 9, 6, 1]⟩,.terminal⟩,⟨⟨17587676925379328,[8, 5, 0, 6, 10, 1]⟩,.terminal⟩,⟨⟨24218766172235264,[6, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨852816159514112,[5, 0, 9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR09RLL : native3View.lookup (894,1280,8,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,8,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR09RLR : native3View.lookup (894,1280,9,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,9,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR09RRL : native3View.lookup (894,1280,10,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,10,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,0) (.branch (2,1) (.branch (0,0) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,3) .done .done) .done))) .done) .done) .done)

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (894,1280,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨29398334780799232,[8, 5, 0, 9, 6, 1]⟩,.terminal⟩,⟨⟨17587676925379328,[8, 5, 0, 6, 10, 1]⟩,.terminal⟩,⟨⟨24218766172235264,[6, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨852816159514112,[5, 0, 9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (894,1280,11,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,11,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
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

theorem source_R10 : hybridView.lookup (894,1280,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨29398334780799232,[8, 5, 0, 9, 6, 1]⟩,.terminal⟩,⟨⟨17587676925379328,[8, 5, 0, 6, 10, 1]⟩,.terminal⟩,⟨⟨24218766172235264,[6, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨852816159514112,[5, 0, 9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11LRL : native3View.lookup (894,1280,12,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,12,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR11LRR : native3View.lookup (894,1280,13,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,13,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨29398334780799232,[8, 5, 0, 9, 6, 1]⟩,.terminal⟩,⟨⟨17587676925379328,[8, 5, 0, 6, 10, 1]⟩,.terminal⟩,⟨⟨24218766172235264,[6, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨852816159514112,[5, 0, 9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (894,1280,14,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,14,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (894,1280,15,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1280,15,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (894,1280,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(0,9432317002704587),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(0,9432317002704587),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨70400129017345792,[6, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨1657465020582144,[0, 3, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,9432317002704587),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR12RL : Box := [(0,9432317002704587),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨70400129017345792,[6, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨1657465020582144,[0, 3, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,9432317002704587),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR12RRL : Box := [(0,9432317002704587),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR12RRL : native3View.lookup (894,1338,0,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1338,0,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,9432317002704587),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR12RRR : native3View.lookup (894,1338,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1338,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (894,1338,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR13L : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR13LL : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨59979782531781376,[12, 0, 6, 1, 11, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12077811506146560,[0, 1, 11, 8, 12]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR13LRL : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR13LRL : native3View.lookup (894,1354,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1354,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR13LRR : native3View.lookup (894,1354,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1354,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR13RL : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨59979782531781376,[12, 0, 6, 1, 11, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12077811506146560,[0, 1, 11, 8, 12]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR13RRL : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR13RRL : native3View.lookup (894,1354,2,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1354,2,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR13RRR : native3View.lookup (894,1354,3,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1354,3,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (894,1354,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR14L : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR14LL : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨59979782531781376,[12, 0, 6, 1, 11, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12077811506146560,[0, 1, 11, 8, 12]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR14LRL : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR14LRL : native3View.lookup (894,1354,4,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1354,4,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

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

def boxR14R : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR14RL : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨59979782531781376,[12, 0, 6, 1, 11, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12077811506146560,[0, 1, 11, 8, 12]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR14RRL : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR14RRL : native3View.lookup (894,1354,5,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,1354,5,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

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

theorem source_R14 : hybridView.lookup (894,1354,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(11790396253380733,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR15L : Box := [(11790396253380733,14148475504056880),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR15LL : Box := [(11790396253380733,14148475504056880),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR15LLL : Box := [(11790396253380733,14148475504056880),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(11790396253380733,14148475504056880),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(11790396253380733,14148475504056880),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(11790396253380733,14148475504056880),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (894,1383,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0894B002
