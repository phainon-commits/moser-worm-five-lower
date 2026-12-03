import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0364B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR00LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR00LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (364,404,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR01RRR : native3View.lookup (364,406,0,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,406,0,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (364,406,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (364,406,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03LRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR03LRR : native3View.lookup (364,406,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,406,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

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

theorem source_R03 : hybridView.lookup (364,406,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(2358079250676146,4716158501352293),(130873398412526144,134410517288540364),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (364,408,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR05RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 3, 1, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 3, 1, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (364,419,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) .done .done))) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR06RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR06RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR06RLL : native3View.lookup (364,419,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,419,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR06RLR : native3View.lookup (364,419,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,419,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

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

theorem source_R06 : hybridView.lookup (364,419,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (364,419,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR08L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR08LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 10, 1, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (364,519,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR09L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (364,521,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR10L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (364,774,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR11L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR11LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (1,0) .done .done)) .done))

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (364,814,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR12L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR12RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 3, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,0) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR12RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

theorem exactR12RRL : native3View.lookup (364,829,0,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,829,0,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨3404751217549824,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨41348824378141952,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨27304018442236160,[4, 12, 9, 10, 3, 1]⟩,(.cut 0 2 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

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

theorem source_R12 : hybridView.lookup (364,829,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR13L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR13RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR13RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨3404751217549824,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨41348824378141952,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨27304018442236160,[4, 12, 9, 10, 3, 1]⟩,(.cut 0 2 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR13RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

theorem exactR13RRL : native3View.lookup (364,829,1,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,829,1,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨3404751217549824,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨41348824378141952,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨27304018442236160,[4, 12, 9, 10, 3, 1]⟩,(.cut 0 2 true (.side 12 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (364,829,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR14L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (364,829,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR15L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (364,829,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0364B003
