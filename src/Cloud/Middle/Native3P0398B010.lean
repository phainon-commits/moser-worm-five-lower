import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0398B010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 6, 4, 10, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 9, 6, 4, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 11]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (398,2566,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR01RL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR01RLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR01RLL : native3View.lookup (398,2571,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2571,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 4, 10, 11]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR01RRL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR01RRL : native3View.lookup (398,2571,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2571,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

theorem exactR01RRR : native3View.lookup (398,2571,2,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2571,2,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (398,2571,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 6, 4, 10, 11]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02LRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 6, 4, 10, 11]⟩,.terminal⟩] (.branch (1,1) (.branch (2,0) .done (.branch (2,1) .done (.branch (1,0) (.branch (2,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done))) .done)

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

theorem exactR02LRR : native3View.lookup (398,2571,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2571,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR02RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 9, 6, 4, 7, 10, 11]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (398,2571,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (398,2571,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 6, 4, 7, 10, 11]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (2,1) .done .done) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 9, 6, 4, 7, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (398,2571,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def boxR05LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 12, 1, 9, 6, 4, 7, 10, 11]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4, 7, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨5259651508061952,[9, 4, 10, 11, 0, 2, 12, 1]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨62409981159735552,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4387961370130432,[9, 4, 10, 0, 12, 1]⟩,(.rotate 4 .terminal)⟩] (.branch (0,3) (.branch (0,0) .done .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (398,2581,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def boxR06LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 12, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨5259651508061952,[9, 4, 10, 11, 0, 2, 12, 1]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨62409981159735552,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4387961370130432,[9, 4, 10, 0, 12, 1]⟩,(.rotate 4 .terminal)⟩] (.branch (0,3) (.branch (0,0) .done .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (398,2581,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07RLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 7, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 10, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (398,2588,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR08RLR : native3View.lookup (398,2588,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2588,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR08RRR : native3View.lookup (398,2588,1,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2588,1,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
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

theorem source_R08 : hybridView.lookup (398,2588,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 10, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 10, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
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

theorem source_R09 : hybridView.lookup (398,2588,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR10LRR : native3View.lookup (398,2588,2,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2588,2,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 4 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨53523724747668480,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨552771583199488,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8293563487562752,[9, 4, 10, 0, 2, 12, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨9687534219497216,[4, 0, 2, 12, 1, 9]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR10RRR : native3View.lookup (398,2588,3,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2588,3,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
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

theorem source_R10 : hybridView.lookup (398,2588,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(219301370312881648,226375608064910089),(-8159090380113836,-7479166181771017),(8610882487532388,12916323731298582),(-11558711371827934,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR11L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(219301370312881648,226375608064910089),(-8159090380113836,-7479166181771017),(8610882487532388,12916323731298582),(-11558711371827934,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR11LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(219301370312881648,226375608064910089),(-8159090380113836,-7479166181771017),(8610882487532388,10763603109415485),(-11558711371827934,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨12325447764228096,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨59732146273699840,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(219301370312881648,226375608064910089),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-11558711371827934,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(219301370312881648,226375608064910089),(-8159090380113836,-7479166181771017),(8610882487532388,12916323731298582),(-11558711371827934,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 9, 4, 7, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (398,2689,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR12L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨29617166186279168,[1, 4, 10, 0, 2, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨28974668631829504,[4, 10, 11, 2, 3, 1]⟩,.terminal⟩,⟨⟨12902681360295680,[10, 11, 0, 8, 5, 1, 4]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨563077859523584,[10, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR12RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def boxR12RLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR12RLL : native3View.lookup (398,2734,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2734,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

theorem exactR12RLR : native3View.lookup (398,2734,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2734,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨29617166186279168,[1, 4, 10, 0, 2, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨28974668631829504,[4, 10, 11, 2, 3, 1]⟩,.terminal⟩,⟨⟨12902681360295680,[10, 11, 0, 8, 5, 1, 4]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨563077859523584,[10, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (398,2734,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-8159090380113836,-6799241983428197),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨20651316409719040,[12, 1, 9, 4, 7, 10, 11, 0, 2]⟩,.terminal⟩,⟨⟨51406277628208896,[2, 12, 1, 9, 6, 4, 7, 10, 11, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)) .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR13RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR13RLL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 6, 4, 7, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨20651316409719040,[12, 1, 9, 4, 7, 10, 11, 0, 2]⟩,.terminal⟩,⟨⟨51406277628208896,[2, 12, 1, 9, 6, 4, 7, 10, 11, 0]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(224607048626902978,226375608064910089),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-6799241983428197,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨20651316409719040,[12, 1, 9, 4, 7, 10, 11, 0, 2]⟩,.terminal⟩,⟨⟨51406277628208896,[2, 12, 1, 9, 6, 4, 7, 10, 11, 0]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (398,2822,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4, 7, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR14RL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 6, 4, 7, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4, 7, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (398,2825,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4, 7, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR15RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR15RLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR15RLL : native3View.lookup (398,2825,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2825,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR15RLR : native3View.lookup (398,2825,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2825,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4, 7, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (398,2825,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0398B010
