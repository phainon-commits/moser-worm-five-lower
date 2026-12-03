import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0364B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR00RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR00RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (364,1131,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR01L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR01LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR01LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (364,1131,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (364,1137,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR03LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR03LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

def boxR03R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR03RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR03RLL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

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

theorem source_R03 : hybridView.lookup (364,1137,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,8842797190035550),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨15672076593483008,[5, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2505281349803008,[4, 0, 9, 2, 10, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2239560646440448,[7, 0, 9, 8, 2, 10, 3, 1, 4]⟩,(.cut 5 8 true (.side 3 true) .terminal (.cut 1 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal))⟩,⟨⟨29126977671123968,[4, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨22513697777077504,[10, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,3) (.branch (0,0) (.branch (2,3) (.branch (2,0) .done (.branch (0,3) .done .done)) .done) .done) .done) .done))

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR04LRL : native3View.lookup (364,1240,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1240,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨15672076593483008,[5, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2505281349803008,[4, 0, 9, 2, 10, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2239560646440448,[7, 0, 9, 8, 2, 10, 3, 1, 4]⟩,(.cut 5 8 true (.side 3 true) .terminal (.cut 1 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal))⟩,⟨⟨29126977671123968,[4, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨22513697777077504,[10, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨15672076593483008,[5, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2505281349803008,[4, 0, 9, 2, 10, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2239560646440448,[7, 0, 9, 8, 2, 10, 3, 1, 4]⟩,(.cut 5 8 true (.side 3 true) .terminal (.cut 1 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal))⟩,⟨⟨29126977671123968,[4, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨22513697777077504,[10, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (364,1240,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(0,1359848396685639),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR05L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(0,1359848396685639),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(0,1359848396685639),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR05RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(0,1359848396685639),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(0,1359848396685639),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR05RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(0,1359848396685639),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

theorem exactR05RRL : native3View.lookup (364,1407,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1407,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(0,1359848396685639),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (364,1407,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(0,1359848396685639),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR06L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(0,1359848396685639),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(0,1359848396685639),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (364,1407,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR07L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR07LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR07LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR07LLL : native3View.lookup (364,1439,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1439,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨3774191956584448,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨68283402081343488,[0, 9, 2, 1, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 4 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR07LRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR07LRL : native3View.lookup (364,1439,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1439,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨3774191956584448,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨68283402081343488,[0, 9, 2, 1, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR07RL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR07RLL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨3774191956584448,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨68283402081343488,[0, 9, 2, 1, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4]⟩,.terminal⟩] .done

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

theorem source_R07 : hybridView.lookup (364,1439,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,7074237752028440),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR08L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR08LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR08LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (364,1443,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR09L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR09RL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR09RLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

theorem exactR09RLL : native3View.lookup (364,1521,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1521,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR09RRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (364,1521,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR10L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR10LL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR10LLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

theorem exactR10LLL : native3View.lookup (364,1521,6,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1521,6,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

theorem exactR10LLR : native3View.lookup (364,1521,7,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1521,7,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR10LRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

theorem exactR10LRL : native3View.lookup (364,1521,8,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1521,8,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

theorem exactR10LRR : native3View.lookup (364,1521,9,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1521,9,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 6, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (364,1521,4,0) = some boxR10 := by native_decide
end FifthStrict.CloudMiddle.Native3P0364B008
