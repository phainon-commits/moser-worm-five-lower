import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-12238635570170754,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-6119317785085377),(4305441243766194,5381801554707742)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-12238635570170754,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-6119317785085377),(4305441243766194,5381801554707742)]

def boxR00LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-6119317785085377),(4305441243766194,5381801554707742)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-6119317785085377),(4305441243766194,5381801554707742)]

def boxR00LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-6119317785085377),(4305441243766194,5381801554707742)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-6119317785085377),(4305441243766194,5381801554707742)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-12238635570170754,-10878787173485114),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-6119317785085377),(4305441243766194,5381801554707742)]

def boxR00RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-6119317785085377),(4305441243766194,5381801554707742)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-6119317785085377),(4305441243766194,5381801554707742)]

def boxR00RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-6119317785085377),(4305441243766194,5381801554707742)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-6119317785085377),(4305441243766194,5381801554707742)]

theorem exactR00RRR : native3View.lookup (270,6706,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,6706,0,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,6706,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR01RLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (270,6999,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,6999,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR01RLR : native3View.lookup (270,6999,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,6999,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨31638404860581120,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨36721068482904064,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨1632509923682560,[2, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨2065610770760192,[9, 1, 4, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,6999,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR02RLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (270,6999,4,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,6999,4,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨31638404860581120,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨36721068482904064,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨1632509923682560,[2, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨2065610770760192,[9, 1, 4, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done))

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,6999,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR03RLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR03RLL : native3View.lookup (270,6999,5,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,6999,5,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (270,6999,6,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,6999,6,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨31638404860581120,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨36721068482904064,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨1632509923682560,[2, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨2065610770760192,[9, 1, 4, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done))

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,6999,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨47628198965614848,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨17368644293234432,[12, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨7060750779078656,[12, 9, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (270,7005,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7005,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨47628198965614848,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨17368644293234432,[12, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨7060750779078656,[12, 9, 8, 5, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (0,3) (.branch (1,1) .done (.branch (2,0) .done (.branch (0,0) .done .done))) .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,7005,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR05L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR05LL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(6458161865649291,7534522176590839),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 3, 10, 1, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨43210559078668800,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨28847034959259136,[7, 0, 2, 5, 1, 4]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) .done .done))

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR05RL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(6458161865649291,7534522176590839),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR05RLL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(6458161865649291,7534522176590839),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨43210559078668800,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨28847034959259136,[7, 0, 2, 5, 1, 4]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) (.branch (0,0) .done .done) .done))

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(6458161865649291,7534522176590839),(-13598483966856393,-12238635570170754),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (270,7121,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7121,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨43210559078668800,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨28847034959259136,[7, 0, 2, 5, 1, 4]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) .done .done))

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,7121,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨35278437847277568,[7, 12, 9, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨11637270259802624,[4, 7, 12, 9, 5, 3, 1]⟩,.terminal⟩,⟨⟨13650860381319168,[12, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11491025549528576,[7, 12, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) .done .done)))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,7131,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR07LL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR07LLL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨35278437847277568,[7, 12, 9, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨11637270259802624,[4, 7, 12, 9, 5, 3, 1]⟩,.terminal⟩,⟨⟨13650860381319168,[12, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11491025549528576,[7, 12, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,3) .done .done))

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(12379916066049770,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 1, 4, 7, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨35278437847277568,[7, 12, 9, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨11637270259802624,[4, 7, 12, 9, 5, 3, 1]⟩,.terminal⟩,⟨⟨13650860381319168,[12, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11491025549528576,[7, 12, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨35278437847277568,[7, 12, 9, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨11637270259802624,[4, 7, 12, 9, 5, 3, 1]⟩,.terminal⟩,⟨⟨13650860381319168,[12, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11491025549528576,[7, 12, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,3) .done .done))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,7131,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨35278437847277568,[7, 12, 9, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨11637270259802624,[4, 7, 12, 9, 5, 3, 1]⟩,.terminal⟩,⟨⟨13650860381319168,[12, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11491025549528576,[7, 12, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (0,0) (.branch (1,0) .done (.branch (0,1) .done (.branch (2,3) .done .done))) .done) .done)))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,7131,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨54959249354386432,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨10858496684267008,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨5556367212056832,[1, 4, 7, 12, 0, 8]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨683480787217664,[9, 1, 4, 7]⟩,.terminal⟩] (.branch (0,0) (.branch (1,0) .done (.branch (1,1) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨54959249354386432,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨10858496684267008,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨5556367212056832,[1, 4, 7, 12, 0, 8]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨683480787217664,[9, 1, 4, 7]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,7202,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR10RLL : native3View.lookup (270,7202,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7202,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨54959249354386432,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨10858496684267008,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨5556367212056832,[1, 4, 7, 12, 0, 8]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨683480787217664,[9, 1, 4, 7]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,7202,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (270,7245,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7245,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,7245,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR12LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,0) .done (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,1) .done .done) .done)) .done)) .done))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (270,7245,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7245,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (270,7245,2,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7245,2,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,7245,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨16798482725469952,[9, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨6602534622251264,[9, 1, 4, 7]⟩,.terminal⟩,⟨⟨29952481736580864,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18704094953625856,[4, 7, 12, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (1,3) .done .done)) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,7246,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR14LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8839014578456656),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8839014578456656),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 7, 12]⟩,.terminal⟩] (.branch (2,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,7250,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR15RLR : native3View.lookup (270,7250,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7250,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,7250,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B023
