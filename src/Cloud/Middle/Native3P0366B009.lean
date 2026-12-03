import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR00L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨17444439744498944,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨46620418431507456,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨7992735861921536,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR00RRL : native3View.lookup (366,942,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR00RRR : native3View.lookup (366,942,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,1,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (366,942,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨17444439744498944,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨46620418431507456,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨7992735861921536,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (0,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done))) .done) .done)

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (366,942,2,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,2,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,942,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR02L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨17444439744498944,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨46620418431507456,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨7992735861921536,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (366,942,3,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,3,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR02RLR : native3View.lookup (366,942,4,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,4,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR02RRL : native3View.lookup (366,942,5,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,5,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR02RRR : native3View.lookup (366,942,6,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,6,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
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

theorem source_R02 : hybridView.lookup (366,942,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨17444439744498944,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨46620418431507456,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨7992735861921536,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR03RLR : native3View.lookup (366,942,7,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,7,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR03RRL : native3View.lookup (366,942,8,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,8,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (366,942,9,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,9,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (366,942,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR04L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨17444439744498944,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨46620418431507456,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨7992735861921536,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (366,942,10,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,10,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (366,942,11,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,11,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR04RRL : native3View.lookup (366,942,12,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,12,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR04RRR : native3View.lookup (366,942,13,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,13,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,942,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨17444439744498944,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨46620418431507456,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨7992735861921536,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (366,942,14,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,14,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (366,942,15,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,15,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) (.branch (0,0) .done .done) .done)

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (366,942,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR06L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨17444439744498944,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨46620418431507456,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨7992735861921536,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR06RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (366,942,16,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,16,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (366,942,17,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,17,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,942,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨17444439744498944,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨46620418431507456,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨7992735861921536,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR07RLL : native3View.lookup (366,942,18,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,18,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR07RLR : native3View.lookup (366,942,19,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,19,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (366,942,20,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,20,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (366,942,21,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,942,21,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,942,7,0) = some boxR07 := by native_decide

def boxR08 : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR08L : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR08LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR08LLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR08LLL : native3View.lookup (366,961,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,961,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (0,3) .done .done) .done)

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR08LRL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR08LRL : native3View.lookup (366,961,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,961,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (0,3) .done .done) .done)

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR08RLL : native3View.lookup (366,961,2,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,961,2,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (0,3) .done .done) .done)

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (366,961,3,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,961,3,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (0,3) .done .done) .done)

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,961,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR09L : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR09LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR09LLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (366,961,4,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,961,4,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR09LRL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (366,961,5,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,961,5,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR09RRL : native3View.lookup (366,961,6,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,961,6,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,961,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR10L : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR10LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR10LLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (366,961,7,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,961,7,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (0,3) .done .done) .done)

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR10RLL : native3View.lookup (366,961,8,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,961,8,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (0,3) .done .done) .done)

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,961,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def boxR11L : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR11LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR11LLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (366,961,9,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,961,9,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,961,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨41519275005094912,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15233747406744832,[5, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9855533203514368,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨5449038422573824,[4, 7, 12, 0, 8, 2, 3, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] (.branch (1,3) (.branch (2,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (1,1) .done (.branch (2,0) .done .done)) .done))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨41519275005094912,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15233747406744832,[5, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9855533203514368,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨5449038422573824,[4, 7, 12, 0, 8, 2, 3, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,972,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR13LLL : native3View.lookup (366,993,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,993,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨67014920865375488,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨760891465798144,[5, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1873922993037824,[4, 0, 2, 5, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2407858713716480,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13LRL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (366,993,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,993,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨67014920865375488,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨760891465798144,[5, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1873922993037824,[4, 0, 2, 5, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2407858713716480,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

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

def boxR13R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13RL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13RLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR13RLL : native3View.lookup (366,993,2,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,993,2,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨67014920865375488,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨760891465798144,[5, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1873922993037824,[4, 0, 2, 5, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2407858713716480,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13RRL : native3View.lookup (366,993,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,993,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨67014920865375488,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨760891465798144,[5, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1873922993037824,[4, 0, 2, 5, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2407858713716480,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,993,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (1,3) (.branch (2,1) .done .done) .done) .done))

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LRL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨49726815014635264,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9295758494299648,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨13035020528993024,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨49726815014635264,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9295758494299648,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨13035020528993024,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨49726815014635264,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9295758494299648,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨13035020528993024,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR14RRR : native3View.lookup (366,994,0,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,994,0,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,994,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨49726815014635264,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9295758494299648,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨13035020528993024,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LRL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨49726815014635264,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9295758494299648,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨13035020528993024,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨49726815014635264,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9295758494299648,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨13035020528993024,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15RLR : native3View.lookup (366,994,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,994,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨49726815014635264,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9295758494299648,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨13035020528993024,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15RRR : native3View.lookup (366,994,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,994,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,994,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B009
