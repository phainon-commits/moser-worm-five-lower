import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0350B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR00LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(0,4305441243766194)]

def boxR00LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (350,24,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,24,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR00RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,1359848396685639),(0,4305441243766194)]

def boxR00RLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (350,24,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,24,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,0) .done (.branch (1,3) (.branch (0,3) .done (.branch (0,1) .done (.branch (2,3) (.branch (1,1) .done .done) .done))) .done)) .done)

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (350,24,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,4305441243766194)]

def boxR01L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(0,1359848396685639),(0,4305441243766194)]

def boxR01LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097),(0,1359848396685639),(0,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(0,1359848396685639),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(0,1359848396685639),(0,4305441243766194)]

def boxR01RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097),(0,1359848396685639),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194),(0,1359848396685639),(0,4305441243766194)]

def boxR01RRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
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

theorem source_R01 : hybridView.lookup (350,25,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR02L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR02LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(0,4305441243766194)]

def boxR02LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR02RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,1359848396685639),(0,4305441243766194)]

def boxR02RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (350,25,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,25,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (350,25,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR03L : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR03LL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(0,4305441243766194)]

def boxR03LLL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (350,25,1,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,25,1,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (350,25,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR04RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

theorem exactR04RLL : native3View.lookup (350,27,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,27,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

theorem exactR04RLR : native3View.lookup (350,27,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,27,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨24601341068559872,[2, 3, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨43940568674671616,[4, 0, 2, 3, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3515684294696448,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (350,27,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR05LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

theorem exactR05LLL : native3View.lookup (350,27,2,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,27,2,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

theorem exactR05LLR : native3View.lookup (350,27,3,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,27,3,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨24601341068559872,[2, 3, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨43940568674671616,[4, 0, 2, 3, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3515684294696448,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨24601341068559872,[2, 3, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨43940568674671616,[4, 0, 2, 3, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3515684294696448,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (350,27,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 6, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (350,44,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (350,44,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,5439393586742556),(0,8610882487532388)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(0,8610882487532388)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR08LLL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨36028797018963968,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨36028797018963968,[2, 3, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(162707468296654125,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

theorem exactR08LLR : native3View.lookup (350,44,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,44,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(0,5439393586742556),(0,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (350,44,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,5439393586742556),(0,8610882487532388)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,8610882487532388)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨36028797018963968,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨36028797018963968,[2, 3, 1, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(162707468296654125,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

theorem exactR09LLR : native3View.lookup (350,44,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,44,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,5439393586742556),(0,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (350,44,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR10RLL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨19517186643735808,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨2266466301008384,[2, 3, 1, 6, 7, 0]⟩,.terminal⟩,⟨⟨44221728333655808,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1033318950539264,[0, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨5018893808988672,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(162707468296654125,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR10RLR : native3View.lookup (350,45,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,45,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (350,45,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,5439393586742556),(0,8610882487532388)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,8610882487532388)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR11LLL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨19517186643735808,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨2266466301008384,[2, 3, 1, 6, 7, 0]⟩,.terminal⟩,⟨⟨44221728333655808,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1033318950539264,[0, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨5018893808988672,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(4716158501352293,9432317002704587),(162707468296654125,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

theorem exactR11LLR : native3View.lookup (350,45,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,45,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,5439393586742556),(0,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (350,45,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR12LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨13361549866333952,[2, 5, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨43961750648123392,[3, 1, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14734293523470592,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR12LRL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR12LRL : native3View.lookup (350,64,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,64,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR12RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨13361549866333952,[2, 5, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨43961750648123392,[3, 1, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14734293523470592,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR12RRL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (350,64,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR13LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR13LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR13LLL : native3View.lookup (350,67,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,67,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR13LRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (350,67,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,67,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR13LRR : native3View.lookup (350,67,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,67,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR13RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR13RRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR13RRL : native3View.lookup (350,67,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,67,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (350,67,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR14L : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR14LL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR14LRL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR14LRL : native3View.lookup (350,67,4,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,67,4,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR14LRR : native3View.lookup (350,67,5,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,67,5,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR14RL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR14RRL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR14RRL : native3View.lookup (350,67,6,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,67,6,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (350,67,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR15L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR15LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR15LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (350,71,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,71,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (350,71,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,71,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨35599225267827200,[4, 7, 0, 8, 2, 5, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36458368770100736,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,0) (.branch (0,3) .done .done) .done)

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (350,71,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0350B000
