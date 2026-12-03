import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0380B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,3537118876014220),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR00LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR00LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR00LRR : native3View.lookup (380,842,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,842,2,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR00RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR00RLL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (380,842,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR01L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨31475409960110848,[4, 0, 9, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨10439636404391680,[2, 10, 1, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30142547673425408,[8, 10, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR01RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

def boxR01RLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨31475409960110848,[4, 0, 9, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨10439636404391680,[2, 10, 1, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30142547673425408,[8, 10, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR01RLR : native3View.lookup (380,900,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,900,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done)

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

theorem source_R01 : hybridView.lookup (380,900,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR02RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR02RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR02RLL : native3View.lookup (380,959,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,959,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (380,959,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR03LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR03LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR03RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR03RLL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (380,959,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR04LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR04RL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR04RRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR04RRL : native3View.lookup (380,962,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,962,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(2358079250676146,4716158501352293),(130873398412526144,134410517288540364),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (380,962,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR05L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 7, 0, 9, 2, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR05RL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR05RLL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(-1076360310941549,0)]

theorem exactR05RLL : native3View.lookup (380,980,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,980,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 7, 0, 9, 2, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR05RRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(-1076360310941549,0)]

theorem exactR05RRL : native3View.lookup (380,980,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,980,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 7, 0, 9, 2, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (380,980,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06LL : Box := [(0,2358079250676146),(113187804032455044,116724922908469264),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨39599983987083776,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7073037384714240,[1, 4, 7, 0, 8, 3]⟩,.terminal⟩,⟨⟨10050972353282560,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨15333600312847360,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (380,997,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,3537118876014219),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(1359848396685639,2039772595028458),(-538180155470775,0)]

def boxR07L : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(1359848396685639,2039772595028458),(-538180155470775,0)]

def boxR07LL : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(1359848396685639,2039772595028458),(-538180155470775,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(1359848396685639,2039772595028458),(-538180155470775,0)]

def boxR07LRL : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(1359848396685639,2039772595028458),(-538180155470775,0)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(1359848396685639,2039772595028458),(-538180155470775,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(2358079250676146,3537118876014219),(116724922908469264,120262041784483484),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(1359848396685639,2039772595028458),(-538180155470775,0)]

def boxR07RL : Box := [(2358079250676146,3537118876014219),(116724922908469264,120262041784483484),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(1359848396685639,2039772595028458),(-538180155470775,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(2358079250676146,3537118876014219),(116724922908469264,120262041784483484),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(1359848396685639,2039772595028458),(-538180155470775,0)]

def boxR07RRL : Box := [(2358079250676146,3537118876014219),(116724922908469264,120262041784483484),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(1359848396685639,2039772595028458),(-538180155470775,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(2358079250676146,3537118876014219),(116724922908469264,120262041784483484),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(1359848396685639,2039772595028458),(-538180155470775,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (380,1022,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,3537118876014219),(113187804032455044,120262041784483484),(1768559438007110,2652839157010665),(14958332363542030,15638256561884849),(5381801554707742,5919981710178516),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def boxR08L : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(1768559438007110,2652839157010665),(14958332363542030,15638256561884849),(5381801554707742,5919981710178516),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 3, 1, 4, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(2358079250676146,3537118876014219),(116724922908469264,120262041784483484),(1768559438007110,2652839157010665),(14958332363542030,15638256561884849),(5381801554707742,5919981710178516),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def boxR08RL : Box := [(2358079250676146,3537118876014219),(116724922908469264,120262041784483484),(1768559438007110,2652839157010665),(14958332363542030,15638256561884849),(5381801554707742,5919981710178516),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 3, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(2358079250676146,3537118876014219),(116724922908469264,120262041784483484),(1768559438007110,2652839157010665),(14958332363542030,15638256561884849),(5381801554707742,5919981710178516),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def boxR08RRL : Box := [(2358079250676146,3537118876014219),(116724922908469264,120262041784483484),(1768559438007110,2652839157010665),(14958332363542030,15638256561884849),(5381801554707742,5919981710178516),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2039772595028458,2719696793371278),(-538180155470775,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(2358079250676146,3537118876014219),(116724922908469264,120262041784483484),(1768559438007110,2652839157010665),(14958332363542030,15638256561884849),(5381801554707742,5919981710178516),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 3, 1, 6, 4, 7]⟩,(.cut 1 7 true (.side 8 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (380,1023,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,3537118876014219),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(14958332363542030,15638256561884849),(5919981710178516,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def boxR09L : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(1768559438007110,3537118876014220),(14958332363542030,15638256561884849),(5919981710178516,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def boxR09LL : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(1768559438007110,3537118876014220),(14958332363542030,15638256561884849),(5919981710178516,6458161865649291),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(1768559438007110,3537118876014220),(14958332363542030,15638256561884849),(5919981710178516,6458161865649291),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def boxR09LRL : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(1768559438007110,3537118876014220),(14958332363542030,15638256561884849),(5919981710178516,6458161865649291),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2039772595028458,2719696793371278),(-538180155470775,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(1768559438007110,3537118876014220),(14958332363542030,15638256561884849),(5919981710178516,6458161865649291),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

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

def boxR09R : Box := [(2358079250676146,3537118876014219),(116724922908469264,120262041784483484),(1768559438007110,3537118876014220),(14958332363542030,15638256561884849),(5919981710178516,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def boxR09RL : Box := [(2358079250676146,3537118876014219),(116724922908469264,120262041784483484),(1768559438007110,3537118876014220),(14958332363542030,15638256561884849),(5919981710178516,6458161865649291),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(2358079250676146,3537118876014219),(116724922908469264,120262041784483484),(1768559438007110,3537118876014220),(14958332363542030,15638256561884849),(5919981710178516,6458161865649291),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(2039772595028458,2719696793371278),(-538180155470775,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R09 : hybridView.lookup (380,1026,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR10LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR10LRL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR10LRL : native3View.lookup (380,1067,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1067,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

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

def boxR10R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR10RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR10RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (380,1067,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR11LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR11LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR11RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (380,1067,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 3, 1, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR12RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

def boxR12RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR12RLL : native3View.lookup (380,1068,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1068,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR12RLR : native3View.lookup (380,1068,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1068,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (380,1068,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (380,1070,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR14L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR14LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR14LRL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (0,1) .done .done) .done))

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR14RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR14RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR14RRL : native3View.lookup (380,1193,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1193,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)))) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (380,1193,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR15LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR15LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR15LRL : native3View.lookup (380,1193,1,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(380,1193,1,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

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

def boxR15R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR15RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR15RRL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (380,1193,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0380B006
