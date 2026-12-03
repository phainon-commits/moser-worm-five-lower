import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR00L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR00LL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR00LRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR00LRL : native3View.lookup (270,5814,15,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5814,15,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR00LRR : native3View.lookup (270,5814,16,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5814,16,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,5814,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR01L : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,5836,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR02L : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,5836,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR03L : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,5836,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 9]⟩,(.cut 2 4 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,5837,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR05L : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 9]⟩,(.cut 2 4 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,5837,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR06L : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR06LL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR06LLL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR06LLL : native3View.lookup (270,5838,1,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5838,1,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR06LLR : native3View.lookup (270,5838,2,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5838,2,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR06LRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR06LRL : native3View.lookup (270,5838,3,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5838,3,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR06LRR : native3View.lookup (270,5838,4,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5838,4,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 0 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR06RL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR06RLL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR06RLL : native3View.lookup (270,5838,5,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5838,5,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR06RLR : native3View.lookup (270,5838,6,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5838,6,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,5838,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR07L : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR07LL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR07LLL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (1,0) (.branch (2,1) (.branch (1,3) .done .done) .done) .done) .done)))

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR07LLR : native3View.lookup (270,5838,7,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5838,7,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 0 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR07RL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR07RLL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR07RLL : native3View.lookup (270,5838,8,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5838,8,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR07RLR : native3View.lookup (270,5838,9,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5838,9,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 0 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,5838,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR08L : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR08LL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR08LRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR08LRL : native3View.lookup (270,5838,10,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5838,10,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR08RL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR08RLL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR08RLL : native3View.lookup (270,5838,11,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5838,11,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

theorem exactR08RLR : native3View.lookup (270,5838,12,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5838,12,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,5838,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR09L : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR09RL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 7, 9, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,5839,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR10L : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR10LL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 7, 9, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] (.branch (1,0) (.branch (0,3) .done .done) .done)

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 0 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR10RL : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 7, 9, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,5839,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-6119317785085377),(2152720621883097,3229080932824645)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-6119317785085377),(2152720621883097,3229080932824645)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-6119317785085377),(2152720621883097,3229080932824645)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨52266592967766272,[7, 2, 5, 1, 6, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19791001070161664,[7, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-6119317785085377),(2152720621883097,3229080932824645)]

def boxR11LRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-6119317785085377),(2152720621883097,3229080932824645)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10763603109415485),(-6799241983428197,-6119317785085377),(2152720621883097,3229080932824645)]

theorem exactR11LRR : native3View.lookup (270,5846,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5846,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-6119317785085377),(2152720621883097,3229080932824645)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,5846,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR12LLL : native3View.lookup (270,5856,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5856,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(4716158501352293,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR12LLR : native3View.lookup (270,5856,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5856,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 0 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨56079375352559872,[7, 9, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨626489136251392,[9, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨9062930234724864,[8, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6288799314391808,[7, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(4716158501352293,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR12LRR : native3View.lookup (270,5856,2,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5856,2,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 0 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR12RLL : native3View.lookup (270,5856,3,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5856,3,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(4716158501352293,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR12RLR : native3View.lookup (270,5856,4,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5856,4,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 0 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨56079375352559872,[7, 9, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨626489136251392,[9, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨9062930234724864,[8, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6288799314391808,[7, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (270,5856,5,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5856,5,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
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

theorem source_R12 : hybridView.lookup (270,5856,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 12]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(10611356628042660,12379916066049770),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,12379916066049770),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,12379916066049770),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,12379916066049770),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (270,5864,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5864,0,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,5864,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(10611356628042660,12379916066049770),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,12379916066049770),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,12379916066049770),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,12379916066049770),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (270,5865,0,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5865,0,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,5865,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(10611356628042660,12379916066049770),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,12379916066049770),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR15LRR : native3View.lookup (270,5925,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5925,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 0 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(10611356628042660,12379916066049770),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (270,5925,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5925,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,12379916066049770),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (270,5925,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,5925,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,5925,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B019
