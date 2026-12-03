import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B047
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR00LL : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR00LLL : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LLR : native3View.lookup (593,1379,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1379,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,1379,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR01LLL : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR01LLR : native3View.lookup (593,1379,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1379,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01LRL : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR01RLL : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR01RLR : native3View.lookup (593,1379,2,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1379,2,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (593,1379,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(0,3537118876014220),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LL : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LLL : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-5439393586742557,-4079545190056918),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨53732131329489664,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18325462708438272,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LLR : native3View.lookup (593,1382,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1382,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-4079545190056918),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨53732131329489664,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18325462708438272,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(0,3537118876014220),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (593,1382,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1382,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (2,1) .done .done)) .done) .done) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RRL : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-4079545190056918),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨53732131329489664,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18325462708438272,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (593,1382,2,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1382,2,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (593,1382,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨24994140283825920,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨7794697028365824,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨14337129342367232,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨3803414712061440,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨21128212671307520,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RLL : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR03RLL : native3View.lookup (593,1385,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1385,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨24994140283825920,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨7794697028365824,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨14337129342367232,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨3803414712061440,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨21128212671307520,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨24994140283825920,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨7794697028365824,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨14337129342367232,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨3803414712061440,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨21128212671307520,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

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

theorem source_R03 : hybridView.lookup (593,1385,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR04LL : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LRL : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,3537118876014220),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (593,1387,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1387,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,1387,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR05LL : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LRL : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,3537118876014220),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05LRR : native3View.lookup (593,1387,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1387,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05RL : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (593,1387,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR06LL : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LRL : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,3537118876014220),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (593,1387,2,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1387,2,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,1387,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(0,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LL : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-5439393586742557,-4079545190056918),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨16804535673964544,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25725835890408448,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨19367078660822528,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨1680748658127104,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨8479395154605312,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨16804535673964544,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25725835890408448,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨19367078660822528,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨1680748658127104,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨8479395154605312,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,1388,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(0,7074237752028440),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(0,3537118876014220),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨25305861563685888,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨20394849375576832,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8465624652695040,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨17891258445970176,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨25305861563685888,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨20394849375576832,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8465624652695040,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨17891258445970176,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,1389,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(0,7074237752028440),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(0,3537118876014220),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨20512545008283392,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24948459756213760,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨18142683437719040,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨8453905835711744,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨20512545008283392,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24948459756213760,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨18142683437719040,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨8453905835711744,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨20512545008283392,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24948459756213760,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨18142683437719040,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨8453905835711744,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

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

theorem source_R09 : hybridView.lookup (593,1390,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(0,3537118876014220),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨23254655952445440,[2, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨16449335833216256,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨12602551151062016,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨14040095510644736,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5710955590559488,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (2,0) .done .done) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RLL : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (593,1391,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1391,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨23254655952445440,[2, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨16449335833216256,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨12602551151062016,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨14040095510644736,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5710955590559488,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RRL : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (593,1391,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1391,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨23254655952445440,[2, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨16449335833216256,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨12602551151062016,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨14040095510644736,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5710955590559488,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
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

theorem source_R10 : hybridView.lookup (593,1391,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,3537118876014220),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11LRL : native3View.lookup (593,1394,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1394,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (593,1394,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1394,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) .done .done))))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (593,1394,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,3537118876014220),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12LRR : native3View.lookup (593,1394,2,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1394,2,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) .done .done)))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,1394,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,3537118876014220),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done .done))

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (593,1394,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1394,3,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,1394,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(0,7074237752028440),(2039772595028458,2379734694199868),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(0,3537118876014220),(2039772595028458,2379734694199868),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨10434572817084416,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨33052150921324800,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨21331962778053632,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨7238907521465088,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (2,0) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2039772595028458,2379734694199868),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2039772595028458,2379734694199868),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RLL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2039772595028458,2379734694199868),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR14RLL : native3View.lookup (593,1397,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1397,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2039772595028458,2379734694199868),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨10434572817084416,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨33052150921324800,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨21331962778053632,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨7238907521465088,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2039772595028458,2379734694199868),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (593,1397,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(0,7074237752028440),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(0,3537118876014220),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨10455322780374272,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨33168914409202432,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨21200912245224704,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨7232444603126528,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (2,0) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done (.branch (2,1) .done .done))) .done)) .done) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RLL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR15RLL : native3View.lookup (593,1398,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1398,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨10455322780374272,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨33168914409202432,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨21200912245224704,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨7232444603126528,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RRL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨10455322780374272,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨33168914409202432,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨21200912245224704,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨7232444603126528,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,1398,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B047
