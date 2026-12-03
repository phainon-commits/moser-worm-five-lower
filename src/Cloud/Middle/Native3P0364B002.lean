import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0364B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(0,3537118876014220),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00LLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(0,3537118876014220),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (364,269,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,5439393586742556),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR01L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(0,5439393586742556),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR01LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(0,2719696793371278),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR01LRL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-679924198342820,0),(-1076360310941549,0)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(0,5439393586742556),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR01RL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(0,2719696793371278),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR01RRL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-679924198342820,0),(-1076360310941549,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (364,275,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,5439393586742556),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR02L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(0,5439393586742556),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR02LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(0,2719696793371278),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR02LRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-679924198342820,0),(-1076360310941549,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(0,5439393586742556),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (364,275,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR03L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR03LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR03LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-679924198342820,0),(-1076360310941549,0)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

theorem exactR03LLR : native3View.lookup (364,275,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,275,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR03LRL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-679924198342820,0),(-1076360310941549,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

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

def boxR03R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR03RL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR03RLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-679924198342820,0),(-1076360310941549,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

theorem exactR03RLR : native3View.lookup (364,275,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,275,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR03RRL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-679924198342820,0),(-1076360310941549,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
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

theorem source_R03 : hybridView.lookup (364,275,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR04L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR04LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR04LLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-679924198342820,0),(-1076360310941549,0)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

theorem exactR04LLR : native3View.lookup (364,275,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,275,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR04RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def boxR04RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-679924198342820,0),(-1076360310941549,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-679924198342820,0),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (364,275,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(0,1359848396685639),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR05LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR05LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(0,1359848396685639),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (364,302,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR06LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def boxR06LLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR06LLR : native3View.lookup (364,315,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,315,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (364,315,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR07L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (364,317,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def boxR08L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (364,342,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def boxR09L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 10, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (364,342,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR10L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR10LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨4943481381472768,[9, 5, 10, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨38140654622650880,[10, 1, 6, 4, 7, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28973458033804288,[4, 0, 9, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) (.branch (1,3) .done (.branch (0,1) (.branch (2,3) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done (.branch (1,2) (.branch (1,1) .done .done) .done))) .done)) .done)) .done))

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨4943481381472768,[9, 5, 10, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨38140654622650880,[10, 1, 6, 4, 7, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28973458033804288,[4, 0, 9, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (364,389,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (364,391,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12RRL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (364,391,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (364,391,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR14RRL : native3View.lookup (364,404,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,404,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R14 : hybridView.lookup (364,404,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15RLL : native3View.lookup (364,404,1,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,404,1,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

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

theorem source_R15 : hybridView.lookup (364,404,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0364B002
