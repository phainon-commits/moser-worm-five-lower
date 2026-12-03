import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B172
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))) .done))

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (270,12231,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12231,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨51791414245362944,[12, 9, 0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨20266179792564992,[4, 12, 9, 0, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,12231,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(6458161865649291,7534522176590839),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(6458161865649291,7534522176590839),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(6458161865649291,7534522176590839),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(6458161865649291,7534522176590839),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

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

theorem source_R01 : hybridView.lookup (270,12267,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(6458161865649291,7534522176590839),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(6458161865649291,7534522176590839),(-5439393586742557,-4079545190056918),(6458161865649291,7534522176590839),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(6458161865649291,7534522176590839),(-5439393586742557,-4079545190056918),(7534522176590839,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4, 12]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,12269,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR03LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR03LLR : native3View.lookup (270,12273,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12273,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (270,12273,2,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12273,2,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 4 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨46427881088088576,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨23424368766881280,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1598986184937728,[2, 1, 6, 4, 7, 12, 9]⟩,.terminal⟩,⟨⟨606357998020352,[1, 4, 7, 12, 9, 2]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,12273,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal (.cut 0 2 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,12297,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR05LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR05LLL : native3View.lookup (270,12297,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12297,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨28671583696480000,[4, 12, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨28528083046504448,[12, 9, 2, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨14857927294943488,[9, 2, 1, 4, 12]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done))

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR05LRL : native3View.lookup (270,12297,1,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12297,1,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨28671583696480000,[4, 12, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨28528083046504448,[12, 9, 2, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨14857927294943488,[9, 2, 1, 4, 12]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done))

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨28671583696480000,[4, 12, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨28528083046504448,[12, 9, 2, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨14857927294943488,[9, 2, 1, 4, 12]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done))

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (270,12297,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (270,12311,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12311,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨61984380836334336,[8, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1904514173586432,[8, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨608157048075776,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7560541979931392,[8, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨61984380836334336,[8, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1904514173586432,[8, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨608157048075776,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7560541979931392,[8, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨61984380836334336,[8, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1904514173586432,[8, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨608157048075776,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7560541979931392,[8, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,12311,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR07LLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨17388694796630272,[8, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20909757026850048,[8, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22410640778607872,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨179958825307904,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1062201185790976,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6419514812417280,[1, 4, 7, 0, 9, 2]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3686826612323584,[4, 7, 9, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (270,12314,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12314,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨17388694796630272,[8, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20909757026850048,[8, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22410640778607872,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨179958825307904,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1062201185790976,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6419514812417280,[1, 4, 7, 0, 9, 2]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3686826612323584,[4, 7, 9, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR07RLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨17388694796630272,[8, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20909757026850048,[8, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22410640778607872,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨179958825307904,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1062201185790976,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6419514812417280,[1, 4, 7, 0, 9, 2]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3686826612323584,[4, 7, 9, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR07RLR : native3View.lookup (270,12314,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12314,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨17388694796630272,[8, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20909757026850048,[8, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22410640778607872,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨179958825307904,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1062201185790976,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6419514812417280,[1, 4, 7, 0, 9, 2]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3686826612323584,[4, 7, 9, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (270,12314,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12314,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,12314,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR08LLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨17388694796630272,[8, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20909757026850048,[8, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22410640778607872,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨179958825307904,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1062201185790976,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6419514812417280,[1, 4, 7, 0, 9, 2]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3686826612323584,[4, 7, 9, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (270,12314,3,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12314,3,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨17388694796630272,[8, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20909757026850048,[8, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22410640778607872,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨179958825307904,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1062201185790976,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6419514812417280,[1, 4, 7, 0, 9, 2]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3686826612323584,[4, 7, 9, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,3) (.branch (0,1) (.branch (2,3) .done (.branch (0,0) .done .done)) .done) .done))

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,3) (.branch (2,1) (.branch (2,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done) .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,12314,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09LLL : native3View.lookup (270,12351,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12351,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09LLR : native3View.lookup (270,12351,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12351,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09LRL : native3View.lookup (270,12351,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12351,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09LRR : native3View.lookup (270,12351,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12351,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR09RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09RLL : native3View.lookup (270,12351,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12351,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09RLR : native3View.lookup (270,12351,5,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12351,5,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09RRL : native3View.lookup (270,12351,6,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12351,6,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09RRR : native3View.lookup (270,12351,7,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12351,7,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,12351,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR10LLL : native3View.lookup (270,12351,8,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12351,8,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR10LLR : native3View.lookup (270,12351,9,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12351,9,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR10RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) (.branch (1,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done) .done) .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,12351,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,14148475504056880),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR11LLL : native3View.lookup (270,12352,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12352,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11LLR : native3View.lookup (270,12352,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12352,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨5939945054853376,[3, 1, 4, 7, 0, 2]⟩,.terminal⟩,⟨⟨45082127241620480,[0, 2, 8, 3, 1, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21035521741454080,[3, 1, 6, 4, 7, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR11RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR11RLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR11RLL : native3View.lookup (270,12352,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12352,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11RLR : native3View.lookup (270,12352,3,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12352,3,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨5939945054853376,[3, 1, 4, 7, 0, 2]⟩,.terminal⟩,⟨⟨45082127241620480,[0, 2, 8, 3, 1, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21035521741454080,[3, 1, 6, 4, 7, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,12352,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨40573088574817024,[3, 1, 4, 7, 0, 2]⟩,.terminal⟩,⟨⟨31484505463110912,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨40573088574817024,[3, 1, 4, 7, 0, 2]⟩,.terminal⟩,⟨⟨31484505463110912,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (270,12353,0,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12353,0,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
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

theorem source_R12 : hybridView.lookup (270,12353,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨40573088574817024,[3, 1, 4, 7, 0, 2]⟩,.terminal⟩,⟨⟨31484505463110912,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨40573088574817024,[3, 1, 4, 7, 0, 2]⟩,.terminal⟩,⟨⟨31484505463110912,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-17678029156913310,-16318180760227671),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (270,12353,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LLL : native3View.lookup (270,12368,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12368,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LRL : native3View.lookup (270,12368,1,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12368,1,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14LRR : native3View.lookup (270,12368,2,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12368,2,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))))

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14RRL : native3View.lookup (270,12368,3,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12368,3,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (270,12368,4,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12368,4,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,12368,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LRL : native3View.lookup (270,12368,5,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12368,5,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15RRL : native3View.lookup (270,12368,6,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12368,6,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,12368,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B172
