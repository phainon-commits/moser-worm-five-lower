import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B175
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 10, 1, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨10563335251062528,[7, 0, 9, 2, 3, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 3 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1000307252188928,[8, 5, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23210248297201664,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9453392107205376,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19329680449806080,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4885965545952256,[4, 12, 9, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3614665134511104,[2, 5, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,12635,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01LRL : native3View.lookup (270,12643,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12643,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01LRR : native3View.lookup (270,12643,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12643,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,2152720621883097),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-2719696793371279,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-2719696793371279,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (270,12643,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12643,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-2719696793371279,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RRR : native3View.lookup (270,12643,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12643,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (270,12643,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR02LL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR02LRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02LRL : native3View.lookup (270,12643,4,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12643,4,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,2152720621883097),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-2719696793371279,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,3) (.branch (1,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,12643,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))) .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-1359848396685640,0),(2152720621883097,3229080932824645),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,12643,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (1,3) .done .done) .done) .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,12716,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7, 12, 9]⟩,(.cut 2 7 true (.side 11 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 4, 12, 9]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,12716,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR06LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 9]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR06RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

theorem exactR06RLL : native3View.lookup (270,12716,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12716,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

theorem exactR06RLR : native3View.lookup (270,12716,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12716,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 1 6 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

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

theorem source_R06 : hybridView.lookup (270,12716,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4, 7, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 9]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 2 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,12716,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,3537118876014220),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,3537118876014220),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,3537118876014220),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,12743,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(3767261088295419,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,2690900777353871)]

def boxR09L : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(3767261088295419,4305441243766194),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,2690900777353871)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨57984320736697856,[8, 1, 6, 4, 7, 9]⟩,.terminal⟩,⟨⟨6582278742087168,[2, 3, 1, 4, 7, 12, 9]⟩,.terminal⟩,⟨⟨6395850935770112,[9, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1095143623372800,[12, 9, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(3767261088295419,4305441243766194),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,2690900777353871)]

def boxR09RL : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(3767261088295419,4305441243766194),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,2690900777353871)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(3767261088295419,4305441243766194),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,2690900777353871)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,3) .done .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (270,12790,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-16318180760227671,-13598483966856393),(2152720621883097,4305441243766194),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR10RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR10RRL : native3View.lookup (270,12794,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12794,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR10RRR : native3View.lookup (270,12794,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12794,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,12794,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (0,1) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done) .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (270,12794,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12LRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR12LRR : native3View.lookup (270,12799,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12799,0,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,12799,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13L : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13LL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13RL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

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

theorem source_R13 : hybridView.lookup (270,12799,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR14LLL : native3View.lookup (270,12801,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12801,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR14LLR : native3View.lookup (270,12801,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12801,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 3, 5, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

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

theorem source_R14 : hybridView.lookup (270,12801,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(3229080932824645,3767261088295419),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR15L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(3229080932824645,3767261088295419),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR15LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(3229080932824645,3767261088295419),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(3229080932824645,3767261088295419),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(3229080932824645,3767261088295419),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,12803,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B175
