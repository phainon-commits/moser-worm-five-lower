import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B157
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨68874134907447552,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨3183459130480384,[0, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR00LLR : native3View.lookup (270,10172,4,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10172,4,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨68874134907447552,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨3183459130480384,[0, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00LRR : native3View.lookup (270,10172,5,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10172,5,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,10172,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR01LL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR01LLL : Box := [(0,2358079250676146),(116724922908469264,118493482346476374),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨34768481281517824,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨18665913539889920,[7, 0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨18623199216520192,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR01LLR : native3View.lookup (270,10295,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10295,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨34768481281517824,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨18665913539889920,[7, 0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨18623199216520192,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR01RLL : Box := [(0,2358079250676146),(116724922908469264,118493482346476374),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨34768481281517824,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨18665913539889920,[7, 0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨18623199216520192,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

theorem exactR01RLR : native3View.lookup (270,10295,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10295,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨34768481281517824,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨18665913539889920,[7, 0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨18623199216520192,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,10295,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,116724922908469264),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LRL : native3View.lookup (270,10320,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10320,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(4716158501352293,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 0 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,10320,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,116724922908469264),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRL : native3View.lookup (270,10320,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10320,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(4716158501352293,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,10320,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def boxR04L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR04LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(0,2152720621883097)]

def boxR04RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) .done (.branch (1,0) (.branch (1,1) .done .done) .done))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(0,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,10353,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR05LLL : native3View.lookup (270,10353,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR05LLR : native3View.lookup (270,10353,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR05LRL : native3View.lookup (270,10353,2,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,2,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR05LRR : native3View.lookup (270,10353,3,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,3,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (270,10353,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (270,10353,5,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,5,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (270,10353,6,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,6,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (270,10353,7,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,7,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,10353,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR06LLL : native3View.lookup (270,10353,8,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,8,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR06LLR : native3View.lookup (270,10353,9,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,9,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR06LRL : native3View.lookup (270,10353,10,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,10,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (270,10353,11,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,11,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR06RLL : native3View.lookup (270,10353,12,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,12,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,10353,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done) .done) .done)))

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR07LRR : native3View.lookup (270,10353,13,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10353,13,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,10353,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-10878787173485114,-9518938776799475),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR08LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-10878787173485114,-9518938776799475),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-10878787173485114,-9518938776799475),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR08LLR : native3View.lookup (270,10355,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10355,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-9518938776799475,-8159090380113836),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-9518938776799475,-8159090380113836),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR08LRL : native3View.lookup (270,10355,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10355,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-9518938776799475,-8159090380113836),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR08LRR : native3View.lookup (270,10355,2,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10355,2,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,10355,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR09LLR : native3View.lookup (270,10355,5,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10355,5,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR09LRR : native3View.lookup (270,10355,6,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10355,6,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR09RLR : native3View.lookup (270,10355,7,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10355,7,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR09RRR : native3View.lookup (270,10355,8,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10355,8,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,10355,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR10LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR10LLR : native3View.lookup (270,10356,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10356,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR10LRL : native3View.lookup (270,10356,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10356,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR10LRR : native3View.lookup (270,10356,2,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10356,2,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR10RLR : native3View.lookup (270,10356,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10356,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR10RRR : native3View.lookup (270,10356,4,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10356,4,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,10356,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR11LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR11LLL : native3View.lookup (270,10356,5,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10356,5,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR11LRL : native3View.lookup (270,10356,6,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10356,6,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR11LRR : native3View.lookup (270,10356,7,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10356,7,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,10356,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR12LRL : native3View.lookup (270,10356,8,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10356,8,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR12LRR : native3View.lookup (270,10356,9,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10356,9,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done .done)))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,10356,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR13LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR13LLL : native3View.lookup (270,10356,10,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10356,10,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,10356,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR14LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR14LLR : native3View.lookup (270,10358,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10358,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR14RLR : native3View.lookup (270,10358,2,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10358,2,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR14RRR : native3View.lookup (270,10358,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10358,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,10358,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR15LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR15LLR : native3View.lookup (270,10359,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR15LRR : native3View.lookup (270,10359,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR15RLR : native3View.lookup (270,10359,2,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,2,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR15RRR : native3View.lookup (270,10359,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,3,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,10359,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B157
