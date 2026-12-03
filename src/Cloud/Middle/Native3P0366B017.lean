import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(0,7074237752028440),(0,5439393586742556),(10763603109415485,11839963420357033),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR00L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(10763603109415485,11839963420357033),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(0,7074237752028440),(0,5439393586742556),(10763603109415485,11839963420357033),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR00RL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(0,7074237752028440),(0,5439393586742556),(10763603109415485,11839963420357033),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(0,7074237752028440),(0,5439393586742556),(10763603109415485,11839963420357033),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,2637,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR01L : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR01LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,2648,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR02L : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR02LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR02LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

theorem exactR02LLR : native3View.lookup (366,2648,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2648,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR02LRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

theorem exactR02LRR : native3View.lookup (366,2648,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2648,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,2648,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR03L : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR03LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR03LLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,2648,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR04L : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR04LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR04LLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

theorem exactR04LLR : native3View.lookup (366,2648,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2648,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR04LRL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

theorem exactR04LRR : native3View.lookup (366,2648,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2648,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,2648,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR05L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR05LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

def boxR05LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,2719696793371278),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨59455373695995392,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨12602220341932544,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

theorem exactR05LLR : native3View.lookup (366,2649,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2649,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def boxR05LRL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,2719696793371278),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨59455373695995392,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨12602220341932544,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR05RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

def boxR05RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨59455373695995392,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨12602220341932544,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

theorem exactR05RLR : native3View.lookup (366,2649,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2649,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def boxR05RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨59455373695995392,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨12602220341932544,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,2649,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR06L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR06LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR06LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4, 12, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR06RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR06RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

theorem exactR06RLL : native3View.lookup (366,2649,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2649,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

theorem exactR06RLR : native3View.lookup (366,2649,3,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2649,3,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR06RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (0,0) .done (.branch (1,0) (.branch (2,1) (.branch (0,1) .done .done) .done) .done)) .done))

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,2649,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR07L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,0) (.branch (2,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR07RL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR07RLL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4, 12, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,2649,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR08L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR08LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

def boxR08LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR08RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

def boxR08RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (1,0) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done) .done))

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291)]

theorem exactR08RLR : native3View.lookup (366,2652,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2652,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def boxR08RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

theorem exactR08RRL : native3View.lookup (366,2652,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2652,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

theorem exactR08RRR : native3View.lookup (366,2652,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2652,2,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,2652,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR09L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,0) (.branch (2,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR09RL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,2652,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR10LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR10LLL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨59399736717674240,[12, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5435318887740160,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨7222538432513536,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

theorem exactR10LLR : native3View.lookup (366,2664,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2664,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR10LRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨59399736717674240,[12, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5435318887740160,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨7222538432513536,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

theorem exactR10LRR : native3View.lookup (366,2664,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2664,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,2664,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR11LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR11LLL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨59399736717674240,[12, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5435318887740160,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨7222538432513536,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

theorem exactR11LLR : native3View.lookup (366,2664,2,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2664,2,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR11LRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨59399736717674240,[12, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5435318887740160,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨7222538432513536,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

theorem exactR11LRR : native3View.lookup (366,2664,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2664,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR11RL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR11RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨59399736717674240,[12, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5435318887740160,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨7222538432513536,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

theorem exactR11RRR : native3View.lookup (366,2664,4,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2664,4,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,2664,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR12LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR12LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨59399736717674240,[12, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5435318887740160,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨7222538432513536,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

theorem exactR12LLR : native3View.lookup (366,2664,5,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2664,5,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR12LRL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨59399736717674240,[12, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5435318887740160,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨7222538432513536,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]

theorem exactR12LRR : native3View.lookup (366,2664,6,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2664,6,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR12RL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR12RLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨59399736717674240,[12, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5435318887740160,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨7222538432513536,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

theorem exactR12RLR : native3View.lookup (366,2664,7,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2664,7,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def boxR12RRL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨59399736717674240,[12, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5435318887740160,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨7222538432513536,[12, 0, 9, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(5381801554707742,6458161865649291)]

theorem exactR12RRR : native3View.lookup (366,2664,8,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2664,8,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,2664,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR13L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR13LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR13LLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6, 4, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨54089114221357056,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨11604836226427648,[0, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6363643590143232,[4, 12, 0, 8, 5, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨54089114221357056,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨11604836226427648,[0, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6363643590143232,[4, 12, 0, 8, 5, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨54089114221357056,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨11604836226427648,[0, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6363643590143232,[4, 12, 0, 8, 5, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,2747,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR14L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR14LL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR14LLL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 4, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def boxR14RL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def boxR14RLL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def boxR14RRL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,2749,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR15L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR15LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR15LLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 12, 9]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR15LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6, 4, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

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

def boxR15R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def boxR15RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def boxR15RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

theorem exactR15RLR : native3View.lookup (366,2749,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2749,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def boxR15RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

theorem exactR15RRR : native3View.lookup (366,2749,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2749,1,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,2749,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B017
