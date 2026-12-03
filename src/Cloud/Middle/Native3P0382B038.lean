import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B038
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR00L : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨8671122410584832,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨41866869425912320,[7, 0, 8, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 7 true (.side 8 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14417288037506304,[5, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4955198615727616,[6, 4, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2147115548196864,[8, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (0,0) .done (.branch (1,0) .done .done))) .done))) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,4228,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨43420556820943872,[6, 4, 7, 0, 2, 5, 10, 1]⟩,.terminal⟩,⟨⟨18688874016576000,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨9948163200408064,[6, 4, 12, 0, 5, 1]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (2,0) .done .done))) .done) .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR01RLL : native3View.lookup (382,4258,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4258,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

theorem exactR01RLR : native3View.lookup (382,4258,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4258,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨43420556820943872,[6, 4, 7, 0, 2, 5, 10, 1]⟩,.terminal⟩,⟨⟨18688874016576000,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨9948163200408064,[6, 4, 12, 0, 5, 1]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,4258,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨42406371209904384,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15184375203558912,[11, 6, 4, 7, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6475560292503552,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨956180587077888,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7035106744883200,[6, 4, 7, 0, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR02RLL : native3View.lookup (382,4276,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4276,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨42406371209904384,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15184375203558912,[11, 6, 4, 7, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6475560292503552,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨956180587077888,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7035106744883200,[6, 4, 7, 0, 2, 10, 1]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨42406371209904384,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15184375203558912,[11, 6, 4, 7, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6475560292503552,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨956180587077888,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7035106744883200,[6, 4, 7, 0, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,4276,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨42406371209904384,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15184375203558912,[11, 6, 4, 7, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6475560292503552,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨956180587077888,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7035106744883200,[6, 4, 7, 0, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR03RLL : native3View.lookup (382,4276,1,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4276,1,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨42406371209904384,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15184375203558912,[11, 6, 4, 7, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6475560292503552,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨956180587077888,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7035106744883200,[6, 4, 7, 0, 2, 10, 1]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) .done (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done))) .done)

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨42406371209904384,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15184375203558912,[11, 6, 4, 7, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6475560292503552,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨956180587077888,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7035106744883200,[6, 4, 7, 0, 2, 10, 1]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,4276,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done .done) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R04 : hybridView.lookup (382,4348,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05LLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done) .done))

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done) .done))) .done)

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,4348,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR06LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,4348,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR07LLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (382,4348,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4348,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (382,4348,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4348,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,4348,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR08LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(0,2719696793371278),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08LLL : native3View.lookup (382,4358,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR08LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08LRL : native3View.lookup (382,4358,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08LRR : native3View.lookup (382,4358,2,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,2,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR08RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(0,2719696793371278),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08RLL : native3View.lookup (382,4358,3,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,3,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR08RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08RRL : native3View.lookup (382,4358,4,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,4,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08RRR : native3View.lookup (382,4358,5,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,5,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,4358,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (382,4358,6,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,6,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (382,4358,7,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,7,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR09LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4, 7]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LRR : native3View.lookup (382,4358,8,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,8,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR09RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09RLL : native3View.lookup (382,4358,9,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,9,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09RLR : native3View.lookup (382,4358,10,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,10,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09RRL : native3View.lookup (382,4358,11,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,11,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09RRR : native3View.lookup (382,4358,12,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,12,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,4358,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (382,4358,13,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,13,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR10RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR10RRL : native3View.lookup (382,4358,14,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4358,14,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,4358,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(0,5439393586742556),(1076360310941548,2152720621883097)]

def boxR11L : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,5439393586742556),(1076360310941548,2152720621883097)]

def boxR11LL : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR11LLL : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR11LLL : native3View.lookup (382,4405,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4405,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨22938494413461248,[6, 4, 7, 12, 0, 9, 8, 5, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨321249417716736,[4, 0, 2, 5, 3, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2839435395839744,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3734586271868160,[6, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3668517959723776,[7, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15923952560710144,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22631358018608128,[1, 11, 6, 4, 7, 0, 8, 5, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 4 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097)]

def boxR11LRL : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097)]

theorem exactR11LRL : native3View.lookup (382,4405,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4405,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨22938494413461248,[6, 4, 7, 12, 0, 9, 8, 5, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨321249417716736,[4, 0, 2, 5, 3, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2839435395839744,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3734586271868160,[6, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3668517959723776,[7, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15923952560710144,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22631358018608128,[1, 11, 6, 4, 7, 0, 8, 5, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 4 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,5439393586742556),(1076360310941548,2152720621883097)]

def boxR11RL : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR11RLL : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR11RLL : native3View.lookup (382,4405,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4405,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨22938494413461248,[6, 4, 7, 12, 0, 9, 8, 5, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨321249417716736,[4, 0, 2, 5, 3, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2839435395839744,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3734586271868160,[6, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3668517959723776,[7, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15923952560710144,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22631358018608128,[1, 11, 6, 4, 7, 0, 8, 5, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097)]

def boxR11RRL : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097)]

theorem exactR11RRL : native3View.lookup (382,4405,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4405,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨22938494413461248,[6, 4, 7, 12, 0, 9, 8, 5, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨321249417716736,[4, 0, 2, 5, 3, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2839435395839744,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3734586271868160,[6, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3668517959723776,[7, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15923952560710144,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22631358018608128,[1, 11, 6, 4, 7, 0, 8, 5, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,4405,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,10763603109415485),(0,5439393586742556),(1076360310941548,2152720621883097)]

def boxR12L : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(0,5439393586742556),(1076360310941548,2152720621883097)]

def boxR12LL : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR12LLL : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(0,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR12LLL : native3View.lookup (382,4405,4,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4405,4,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨22938494413461248,[6, 4, 7, 12, 0, 9, 8, 5, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨321249417716736,[4, 0, 2, 5, 3, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2839435395839744,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3734586271868160,[6, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3668517959723776,[7, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15923952560710144,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22631358018608128,[1, 11, 6, 4, 7, 0, 8, 5, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 4 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨22938494413461248,[6, 4, 7, 12, 0, 9, 8, 5, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨321249417716736,[4, 0, 2, 5, 3, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2839435395839744,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3734586271868160,[6, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3668517959723776,[7, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15923952560710144,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22631358018608128,[1, 11, 6, 4, 7, 0, 8, 5, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (0,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(0,5439393586742556),(1076360310941548,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨22938494413461248,[6, 4, 7, 12, 0, 9, 8, 5, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨321249417716736,[4, 0, 2, 5, 3, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2839435395839744,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3734586271868160,[6, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3668517959723776,[7, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15923952560710144,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22631358018608128,[1, 11, 6, 4, 7, 0, 8, 5, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (0,3) .done .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,4405,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR13LLL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR13LLL : native3View.lookup (382,4412,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR13LLR : native3View.lookup (382,4412,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 4 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13LRL : native3View.lookup (382,4412,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13LRR : native3View.lookup (382,4412,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,3,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 4 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (382,4412,4,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,4,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 4 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (382,4412,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR14LLL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR14LLL : native3View.lookup (382,4412,5,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,5,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR14LLR : native3View.lookup (382,4412,6,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,6,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14LRL : native3View.lookup (382,4412,7,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,7,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14LRR : native3View.lookup (382,4412,8,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,8,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (382,4412,9,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,9,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR14RLR : native3View.lookup (382,4412,10,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,10,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (382,4412,11,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,11,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (382,4412,12,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,12,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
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

theorem source_R14 : hybridView.lookup (382,4412,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR15LLL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR15LLL : native3View.lookup (382,4412,26,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,26,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR15LLR : native3View.lookup (382,4412,27,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4412,27,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 4 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 4 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 4 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 4 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,4412,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B038
