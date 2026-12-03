import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B187
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR00RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,14407,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,19454153818078210),(-13598483966856393,-12238635570170754),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-9518938776799475,-8839014578456656),(0,1076360310941548)]

def boxR01L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,19454153818078210),(-13598483966856393,-12238635570170754),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-9518938776799475,-8839014578456656),(0,1076360310941548)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,19454153818078210),(-13598483966856393,-12238635570170754),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-9518938776799475,-8839014578456656),(0,1076360310941548)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,14515,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,14545,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 2 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR03RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

theorem exactR03RRL : native3View.lookup (270,14545,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14545,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

theorem exactR03RRR : native3View.lookup (270,14545,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14545,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,14545,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR04RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

theorem exactR04RRL : native3View.lookup (270,14545,2,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14545,2,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (0,1) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,14545,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,14545,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 7, 0]⟩,(.rotate 6 .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (270,14580,0,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14580,0,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 7, 0]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,14580,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 0]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR07RLL : native3View.lookup (270,14580,1,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14580,1,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR07RLR : native3View.lookup (270,14580,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14580,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR07RRR : native3View.lookup (270,14580,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14580,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,14580,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 0]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR08RLL : native3View.lookup (270,14580,4,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14580,4,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR08RLR : native3View.lookup (270,14580,5,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14580,5,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR08RRL : native3View.lookup (270,14580,6,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14580,6,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,14580,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (270,14580,7,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14580,7,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (270,14580,8,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14580,8,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09LRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (270,14580,9,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14580,9,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR09LRR : native3View.lookup (270,14580,10,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14580,10,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,14580,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 11, 4, 7, 0]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,14582,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 0]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR11RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 11, 4, 7, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (270,14582,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14582,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 11, 4, 7, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (270,14582,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 0]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (270,14582,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14582,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done .done))

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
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

theorem source_R12 : hybridView.lookup (270,14582,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR13L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,14838,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR14L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR14RL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4, 7, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (0,3) .done (.branch (1,1) .done .done)) .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR14RRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 0, 2, 3, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR14RRR : native3View.lookup (270,14838,0,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14838,0,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,14838,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,3537118876014220),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR15L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR15LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR15LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR15LLL : native3View.lookup (270,14869,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14869,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR15LLR : native3View.lookup (270,14869,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,14869,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR15RL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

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

theorem source_R15 : hybridView.lookup (270,14869,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B187
