import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B169
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR00L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨38706517318468864,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15040793950474752,[7, 0, 2, 3, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨13791493029491968,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2544330862704896,[1, 4, 7, 12, 0, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1974458876787456,[8, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR00RL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR00RLL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR00RLL : native3View.lookup (270,10866,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10866,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨38706517318468864,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15040793950474752,[7, 0, 2, 3, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨13791493029491968,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2544330862704896,[1, 4, 7, 12, 0, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1974458876787456,[8, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR00RRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR00RRL : native3View.lookup (270,10866,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10866,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR00RRR : native3View.lookup (270,10866,2,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10866,2,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,10866,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨42069695828516352,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29987898209411584,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨42069695828516352,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29987898209411584,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,3) .done .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,10942,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR02LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR02LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR02RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR02RLR : native3View.lookup (270,11120,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11120,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,11120,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR03RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR03RLL : native3View.lookup (270,11120,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11120,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (2,1) (.branch (0,3) (.branch (0,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)) .done) .done) .done)

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,11120,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR04L : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR04LL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨61571926736728064,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨10485667301199872,[0, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def boxR04LRL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR04LRR : native3View.lookup (270,11143,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11143,1,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR04RL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨61571926736728064,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨10485667301199872,[0, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR04RRL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR04RRR : native3View.lookup (270,11143,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11143,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,11143,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-8159090380113836,-5439393586742557),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(11839963420357033,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR05L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-8159090380113836,-5439393586742557),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR05LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-8159090380113836,-5439393586742557),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR05LLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨16702801431281408,[6, 4, 7, 12, 0, 5, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15661108308611328,[10, 1, 11, 6, 4, 7, 12, 9, 0]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24014777238540800,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10683125086397440,[11, 6, 4, 7, 12, 0, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4995781973096960,[7, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) (.branch (2,3) (.branch (1,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done) .done) .done) .done)

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-6799241983428197,-5439393586742557),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

theorem exactR05LLR : native3View.lookup (270,11176,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11176,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨16702801431281408,[6, 4, 7, 12, 0, 5, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15661108308611328,[10, 1, 11, 6, 4, 7, 12, 9, 0]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24014777238540800,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10683125086397440,[11, 6, 4, 7, 12, 0, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4995781973096960,[7, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-8159090380113836,-5439393586742557),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨16702801431281408,[6, 4, 7, 12, 0, 5, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15661108308611328,[10, 1, 11, 6, 4, 7, 12, 9, 0]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24014777238540800,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10683125086397440,[11, 6, 4, 7, 12, 0, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4995781973096960,[7, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,11176,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR06LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR06LLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

theorem exactR06LLL : native3View.lookup (270,11194,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11194,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def boxR06LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,5381801554707742)]

theorem exactR06LRL : native3View.lookup (270,11194,1,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11194,1,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR06RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR06RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

theorem exactR06RLL : native3View.lookup (270,11194,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11194,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def boxR06RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) (.branch (0,3) (.branch (2,1) (.branch (1,3) .done .done) .done) .done) .done)) .done)

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,11194,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR07L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR07LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR07LLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

theorem exactR07LLL : native3View.lookup (270,11194,3,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11194,3,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def boxR07LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,5381801554707742)]

theorem exactR07LRL : native3View.lookup (270,11194,4,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11194,4,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR07RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR07RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

theorem exactR07RLL : native3View.lookup (270,11194,5,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11194,5,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def boxR07RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,5381801554707742)]

theorem exactR07RRL : native3View.lookup (270,11194,6,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11194,6,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) (.branch (0,3) (.branch (2,1) .done .done) .done) .done)) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,11194,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR08L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR08LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR08LLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,1) (.branch (0,1) .done .done) .done) .done))

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,11194,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-10878787173485114,-10198862975142295),(10763603109415485,11839963420357033),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR09L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-10878787173485114,-10198862975142295),(10763603109415485,11839963420357033),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(10763603109415485,11839963420357033),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) (.branch (2,3) (.branch (1,1) (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done))) .done) .done) .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,11208,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-10878787173485114,-10198862975142295),(10763603109415485,11839963420357033),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR10L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-10878787173485114,-10198862975142295),(10763603109415485,11839963420357033),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(10763603109415485,11839963420357033),(-12918559768513574,-12238635570170754),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,11208,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(11839963420357033,12378143575827807),(-12238635570170754,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(11839963420357033,12378143575827807),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(11839963420357033,12378143575827807),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,11224,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(11839963420357033,12378143575827807),(-12238635570170754,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR12L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(11839963420357033,12378143575827807),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(11839963420357033,12378143575827807),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,11235,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-8159090380113836,-7479166181771017),(10763603109415485,11301783264886259),(-11558711371827934,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-8159090380113836,-7479166181771017),(10763603109415485,11301783264886259),(-11558711371827934,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-8159090380113836,-7479166181771017),(10763603109415485,11301783264886259),(-11558711371827934,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR13RL : Box := [(2358079250676146,4716158501352293),(113187804032455044,116724922908469264),(0,7074237752028440),(-8159090380113836,-7479166181771017),(10763603109415485,11301783264886259),(-11558711371827934,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 7, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-8159090380113836,-7479166181771017),(10763603109415485,11301783264886259),(-11558711371827934,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨18891059740058368,[4, 7, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨52786037078553600,[0, 1, 4, 7]⟩,.terminal⟩,⟨⟨380497219315968,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (0,1) .done .done)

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

theorem source_R13 : hybridView.lookup (270,11244,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14LRL : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR14LRR : native3View.lookup (270,11278,0,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11278,0,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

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

theorem source_R14 : hybridView.lookup (270,11278,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR15L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR15LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR15LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR15LRL : native3View.lookup (270,11278,1,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11278,1,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR15LRR : native3View.lookup (270,11278,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,11278,2,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR15RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (270,11278,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B169
