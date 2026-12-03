import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR00L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR00LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR00LRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-24477271140341506,-23117422743655867),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨36028797018963968,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨36028797018963968,[2, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,4379,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (0,1) .done (.branch (0,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)))

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (0,3) (.branch (1,0) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done) .done)) .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR01RLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 10, 1, 6, 4, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 9]⟩,.terminal⟩] .done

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

theorem source_R01 : hybridView.lookup (270,4421,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 6, 4, 7, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 6, 4, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,0) .done .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,4421,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 6, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 6, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,4421,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def boxR04LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,5381801554707742)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 6, 4, 7, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,4437,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR05LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 4, 7, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,4448,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR06LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR06LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR06LLL : native3View.lookup (270,4448,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4448,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR06LLR : native3View.lookup (270,4448,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4448,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR06LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR06LRL : native3View.lookup (270,4448,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4448,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR06RLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR06RLR : native3View.lookup (270,4448,3,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4448,3,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,4448,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 6, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 9]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,4448,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 6, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 6, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,4448,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(7074237752028440,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR09L : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR09LL : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR09LLL : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR09LRL : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (0,1) .done .done)) .done))

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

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

def boxR09R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR09RL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR09RRL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR09RRL : native3View.lookup (270,4462,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4462,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR09RRR : native3View.lookup (270,4462,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4462,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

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

theorem source_R09 : hybridView.lookup (270,4462,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR10L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR10LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR10LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done))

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

def boxR10R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR10RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR10RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (270,4489,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR11LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR11LRR : native3View.lookup (270,4492,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4492,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR11RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR11RRR : native3View.lookup (270,4492,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4492,1,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,4492,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR12LRL : native3View.lookup (270,4492,2,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4492,2,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR12RRL : native3View.lookup (270,4492,3,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4492,3,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (270,4492,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR13LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR13LLL : native3View.lookup (270,4492,4,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4492,4,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR13LLR : native3View.lookup (270,4492,5,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4492,5,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR13RLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR13RLR : native3View.lookup (270,4492,6,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4492,6,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,0) .done (.branch (1,0) .done .done)) .done)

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

theorem source_R13 : hybridView.lookup (270,4492,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR14RLL : native3View.lookup (270,4492,7,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4492,7,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4]⟩,.terminal⟩] .done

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

theorem source_R14 : hybridView.lookup (270,4492,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR15LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,4492,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B014
