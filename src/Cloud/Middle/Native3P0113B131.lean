import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B131
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LLR : native3View.lookup (113,4278,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LRL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LRL : native3View.lookup (113,4278,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LRR : native3View.lookup (113,4278,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,2,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) (.branch (1,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done) .done)))

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RRL : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00RRL : native3View.lookup (113,4278,3,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,3,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00RRR : native3View.lookup (113,4278,4,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,4,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,4278,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,4278,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (113,4278,5,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,5,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,4278,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LRL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03LRL : native3View.lookup (113,4278,6,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,6,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (113,4278,7,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,7,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03RRL : native3View.lookup (113,4278,8,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,8,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (113,4278,9,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,9,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,4278,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04LRL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (113,4278,10,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,10,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (113,4278,11,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,11,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,4278,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LRL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05LRL : native3View.lookup (113,4278,12,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,12,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05LRR : native3View.lookup (113,4278,13,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,13,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (113,4278,14,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,14,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (113,4278,15,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,15,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,4278,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (1,0) .done .done)))

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06LRL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) .done .done) .done)

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (113,4278,16,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,16,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RL : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRL : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) .done .done) .done)

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(56593902016227524,58951981266903670),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (113,4278,17,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4278,17,0),boxR06RRR,exactR06RRR,hit⟩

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

theorem source_R06 : hybridView.lookup (113,4278,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR07LLR : native3View.lookup (113,4279,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR07LRL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR07LRL : native3View.lookup (113,4279,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR07LRR : native3View.lookup (113,4279,2,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,2,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR07RL : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR07RRL : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR07RRL : native3View.lookup (113,4279,3,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,3,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR07RRR : native3View.lookup (113,4279,4,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,4,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,4279,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08LRL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR08LRL : native3View.lookup (113,4279,5,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,5,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨31760043863788288,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20466618878759680,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13406657230224640,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5294916043518464,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1129358021636864,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,1) .done .done))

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

def boxR08R : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08RL : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,4279,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09LLR : native3View.lookup (113,4279,6,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,6,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09LRL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09LRL : native3View.lookup (113,4279,7,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,7,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09LRR : native3View.lookup (113,4279,8,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,8,0),boxR09LRR,exactR09LRR,hit⟩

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

def boxR09R : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09RL : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09RLL : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09RLR : native3View.lookup (113,4279,9,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,9,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09RRL : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09RRL : native3View.lookup (113,4279,10,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,10,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09RRR : native3View.lookup (113,4279,11,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,11,0),boxR09RRR,exactR09RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,4279,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10LRL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨31760043863788288,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20466618878759680,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13406657230224640,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5294916043518464,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1129358021636864,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,1) .done .done))

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10RL : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10RRL : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨31760043863788288,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20466618878759680,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13406657230224640,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5294916043518464,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1129358021636864,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,1) .done .done))

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,4279,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR11LLL : native3View.lookup (113,4279,12,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,12,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR11LLR : native3View.lookup (113,4279,13,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,13,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨31760043863788288,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20466618878759680,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13406657230224640,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5294916043518464,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1129358021636864,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,0) .done .done))

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done)))

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨31760043863788288,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20466618878759680,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13406657230224640,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5294916043518464,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1129358021636864,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,0) .done .done))

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,4279,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR12LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR12LLL : native3View.lookup (113,4279,14,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,14,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 1, 3, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨31760043863788288,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20466618878759680,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13406657230224640,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5294916043518464,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1129358021636864,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR12RL : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 1, 3, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨31760043863788288,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20466618878759680,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13406657230224640,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5294916043518464,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1129358021636864,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,4279,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (113,4279,15,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,15,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13LLR : native3View.lookup (113,4279,16,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,16,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨31760043863788288,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20466618878759680,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13406657230224640,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5294916043518464,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1129358021636864,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,0) .done .done))

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13RL : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13RLL : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13RLL : native3View.lookup (113,4279,17,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,17,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13RLR : native3View.lookup (113,4279,18,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4279,18,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨31760043863788288,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20466618878759680,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13406657230224640,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5294916043518464,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1129358021636864,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,0) .done .done))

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

theorem source_R13 : hybridView.lookup (113,4279,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨31760043863788288,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20466618878759680,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13406657230224640,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5294916043518464,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1129358021636864,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR14RL : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 3, 7, 12]⟩,(.cut 4 9 true (.side 11 true) (.cut 0 4 true (.side 11 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨31760043863788288,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20466618878759680,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13406657230224640,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5294916043518464,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1129358021636864,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (113,4279,7,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR15LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR15LLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR15LLL : native3View.lookup (113,4284,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4284,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR15LRL : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR15LRL : native3View.lookup (113,4284,1,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4284,1,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR15RLL : native3View.lookup (113,4284,2,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4284,2,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨21204820087096064,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨7496022766540800,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨25224266542211328,[4, 0, 9, 2, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18132484642079744,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (0,3) .done .done) .done)

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RRL : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR15RRL : native3View.lookup (113,4284,3,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4284,3,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨21204820087096064,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨7496022766540800,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨25224266542211328,[4, 0, 9, 2, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18132484642079744,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (0,3) .done .done) .done)

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,4284,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B131
