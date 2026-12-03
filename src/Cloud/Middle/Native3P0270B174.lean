import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B174
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (270,12567,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12567,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) .done .done)))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,0) .done (.branch (1,1) .done .done)))

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00RRR : native3View.lookup (270,12567,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12567,1,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,12567,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (270,12567,2,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12567,2,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (270,12567,3,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12567,3,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01LRL : native3View.lookup (270,12567,4,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12567,4,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (270,12567,5,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12567,5,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RLR : native3View.lookup (270,12567,6,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12567,6,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (270,12567,7,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12567,7,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,12567,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (270,12567,8,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12567,8,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,12567,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨17129513949262336,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38875833678882304,[4, 12, 0, 2, 8, 3, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16052246409783296,[1, 4, 7, 0, 2, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(2152720621883097,4305441243766194),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨17129513949262336,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38875833678882304,[4, 12, 0, 2, 8, 3, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16052246409783296,[1, 4, 7, 0, 2, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,12572,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(3229080932824645,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(3229080932824645,4305441243766194),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(3229080932824645,4305441243766194),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR04RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-12238635570170754,-10878787173485114),(4305441243766194,5381801554707742),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-12238635570170754,-10878787173485114),(5381801554707742,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (270,12577,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12577,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨43199475200062976,[0, 2, 3, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28858118837864960,[4, 12, 0, 2, 10, 1]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,12577,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(3229080932824645,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(3229080932824645,4305441243766194),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR05LLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-13598483966856393,-12238635570170754),(4305441243766194,5381801554707742),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (270,12577,1,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12577,1,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-13598483966856393,-12238635570170754),(5381801554707742,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨43199475200062976,[0, 2, 3, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28858118837864960,[4, 12, 0, 2, 10, 1]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(3229080932824645,4305441243766194),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR05RLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-12238635570170754,-10878787173485114),(4305441243766194,5381801554707742),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (270,12577,2,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12577,2,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(3229080932824645,4305441243766194),(-12238635570170754,-10878787173485114),(5381801554707742,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (270,12577,3,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12577,3,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨43199475200062976,[0, 2, 3, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28858118837864960,[4, 12, 0, 2, 10, 1]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,12577,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done .done))

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (270,12610,0,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12610,0,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06RRR : native3View.lookup (270,12610,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12610,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (270,12610,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (270,12610,2,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12610,2,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (270,12610,3,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12610,3,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07LRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done .done))

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR07LRR : native3View.lookup (270,12610,4,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12610,4,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR07RLL : native3View.lookup (270,12610,5,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12610,5,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR07RLR : native3View.lookup (270,12610,6,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12610,6,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR07RRL : native3View.lookup (270,12610,7,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12610,7,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR07RRR : native3View.lookup (270,12610,8,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12610,8,0),boxR07RRR,exactR07RRR,hit⟩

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

theorem source_R07 : hybridView.lookup (270,12610,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨323018470023680,[0, 2, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 6 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨37805930674219264,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10727281672220416,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨4899751239699712,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2385877299330304,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15915734682434560,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR08RLL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨323018470023680,[0, 2, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 6 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨37805930674219264,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10727281672220416,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨4899751239699712,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2385877299330304,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15915734682434560,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,0) .done .done)) .done))

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨323018470023680,[0, 2, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 6 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨37805930674219264,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10727281672220416,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨4899751239699712,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2385877299330304,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15915734682434560,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,12615,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09RRL : native3View.lookup (270,12634,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12634,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09RRR : native3View.lookup (270,12634,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12634,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 1 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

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

theorem source_R09 : hybridView.lookup (270,12634,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR10RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10RRL : native3View.lookup (270,12634,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12634,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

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

theorem source_R10 : hybridView.lookup (270,12634,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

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

theorem source_R11 : hybridView.lookup (270,12634,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR12LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR12LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (270,12634,3,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12634,3,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12LRR : native3View.lookup (270,12634,4,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12634,4,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,12634,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR13LRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13LRL : native3View.lookup (270,12634,5,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12634,5,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,2152720621883097),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-2719696793371279,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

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

theorem source_R13 : hybridView.lookup (270,12634,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,12634,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨10563335251062528,[7, 0, 9, 2, 3, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 3 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1000307252188928,[8, 5, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23210248297201664,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9453392107205376,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19329680449806080,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4885965545952256,[4, 12, 9, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3614665134511104,[2, 5, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done))

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,12635,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B174
