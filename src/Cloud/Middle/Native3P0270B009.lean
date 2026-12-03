import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR00LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

theorem exactR00LLL : native3View.lookup (270,2291,1,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2291,1,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

theorem exactR00LLR : native3View.lookup (270,2291,2,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2291,2,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR00LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

theorem exactR00LRL : native3View.lookup (270,2291,3,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2291,3,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

theorem exactR00LRR : native3View.lookup (270,2291,4,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2291,4,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,2291,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-23117422743655867),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,2291,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def boxR02L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def boxR02RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def boxR02RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

theorem exactR02RRL : native3View.lookup (270,2365,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2365,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 4, 7, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (270,2365,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def boxR03L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def boxR03RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def boxR03RLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

theorem exactR03RLL : native3View.lookup (270,2365,1,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2365,1,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R03 : hybridView.lookup (270,2365,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR04L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR04LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR04RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (270,2371,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR05LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-22437498545313047,-21757574346970227),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,2375,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(17685594380071100,21222713256085320),(-25837119537027145,-24477271140341506),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(-25837119537027145,-24477271140341506),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR06LL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(-25837119537027145,-24477271140341506),(4305441243766194,5381801554707742),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(-25837119537027145,-24477271140341506),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR06LRL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(-25837119537027145,-24477271140341506),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(-25837119537027145,-24477271140341506),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(-25837119537027145,-24477271140341506),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR06RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(-25837119537027145,-24477271140341506),(4305441243766194,5381801554707742),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR06RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(-25837119537027145,-24477271140341506),(4305441243766194,5381801554707742),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(-25837119537027145,-24477271140341506),(4305441243766194,5381801554707742),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(-25837119537027145,-24477271140341506),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (270,2403,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(-24477271140341506,-23797346941998687),(6458161865649291,7534522176590839),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(-24477271140341506,-23797346941998687),(6458161865649291,7534522176590839),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(-24477271140341506,-23797346941998687),(6458161865649291,7534522176590839),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,2470,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-23117422743655867,-22437498545313047),(6458161865649291,7534522176590839),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097)]

def boxR08L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-23117422743655867,-22437498545313047),(6458161865649291,7534522176590839),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-23117422743655867,-22437498545313047),(6458161865649291,7534522176590839),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097)]

def boxR08RL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-23117422743655867,-22437498545313047),(6458161865649291,7534522176590839),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-23117422743655867,-22437498545313047),(6458161865649291,7534522176590839),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,2514,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-24477271140341506,-23117422743655867),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR09L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-24477271140341506,-23117422743655867),(5381801554707742,6458161865649291),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-24477271140341506,-23117422743655867),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR09RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-24477271140341506,-23117422743655867),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-24477271140341506,-23117422743655867),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,2539,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨44414165025525504,[7, 2, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12535300840022272,[0, 2, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9055626427590656,[0, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6052501744789504,[7, 2, 3, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,2625,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR11L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨48909744559536384,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2854735748197632,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨16489389579995648,[8, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3803724150198272,[2, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,2666,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR12L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨48909744559536384,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2854735748197632,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨16489389579995648,[8, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3803724150198272,[2, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,2666,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR13L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR13LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR13LRL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-17678029156913310),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

theorem exactR13LRL : native3View.lookup (270,2688,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2688,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR13RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (270,2688,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR14L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR14RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done) .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,2688,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR15L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR15LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 2, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR15LRL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-17678029156913310),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

theorem exactR15LRR : native3View.lookup (270,2705,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,2705,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (0,1) .done .done) .done) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,2705,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B009
