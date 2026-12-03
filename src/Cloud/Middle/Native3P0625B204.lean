import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B204
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR00LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR00LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00LLL : native3View.lookup (625,9645,10,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9645,10,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00LLR : native3View.lookup (625,9645,11,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9645,11,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (2,1) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RLL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00RLL : native3View.lookup (625,9645,12,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9645,12,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00RLR : native3View.lookup (625,9645,13,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9645,13,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00RRL : native3View.lookup (625,9645,14,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9645,14,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00RRR : native3View.lookup (625,9645,15,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9645,15,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,9645,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,9645,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LRL : native3View.lookup (625,9646,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9646,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 3, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,9646,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR03LL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LRL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RRL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,9646,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,9646,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR05LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR05LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR05LLL : native3View.lookup (625,9649,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9649,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR05LLR : native3View.lookup (625,9649,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9649,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR05LRL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR05LRL : native3View.lookup (625,9649,2,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9649,2,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR05LRR : native3View.lookup (625,9649,3,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9649,3,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR05RL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR05RLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR05RLL : native3View.lookup (625,9649,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9649,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR05RRL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,9649,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR06LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR06LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR06LLL : native3View.lookup (625,9649,5,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9649,5,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR06LLR : native3View.lookup (625,9649,6,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9649,6,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR06LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR06LRL : native3View.lookup (625,9649,7,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9649,7,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR06LRR : native3View.lookup (625,9649,8,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9649,8,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR06RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR06RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR06RLL : native3View.lookup (625,9649,9,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9649,9,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR06RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,9649,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR07RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR07RLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR07RLL : native3View.lookup (625,9651,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR07RLR : native3View.lookup (625,9651,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (625,9651,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,9651,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR09LLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR09LLL : native3View.lookup (625,9651,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR09LLR : native3View.lookup (625,9651,3,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,3,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR09LRL : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR09LRL : native3View.lookup (625,9651,4,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,4,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR09LRR : native3View.lookup (625,9651,5,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,5,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,9651,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR10LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR10LLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR10LRL : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,0) (.branch (2,1) .done (.branch (1,1) .done .done)) .done) .done)

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR10LRR : native3View.lookup (625,9651,6,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,6,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,9651,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR11LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR11LLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11LLL : native3View.lookup (625,9651,7,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,7,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11LLR : native3View.lookup (625,9651,8,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,8,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR11LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11LRL : native3View.lookup (625,9651,9,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,9,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11LRR : native3View.lookup (625,9651,10,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,10,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11RRL : native3View.lookup (625,9651,11,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,11,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11RRR : native3View.lookup (625,9651,12,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,12,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (625,9651,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR12LLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR12LLR : native3View.lookup (625,9651,13,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,13,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR12LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR12LRR : native3View.lookup (625,9651,14,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,14,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR12RLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR12RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR12RRR : native3View.lookup (625,9651,15,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9651,15,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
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

theorem source_R12 : hybridView.lookup (625,9651,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(0,2719696793371278),(-2152720621883098,0),(0,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(0,2719696793371278),(-2152720621883098,0),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR13LL : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(0,2719696793371278),(-2152720621883098,0),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(0,2719696793371278),(-2152720621883098,0),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR13LRL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,14148475504056880),(0,2719696793371278),(-2152720621883098,0),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) (.branch (2,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done) .done)

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,14148475504056880),(0,2719696793371278),(-2152720621883098,0),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR13LRR : native3View.lookup (625,9656,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9656,0,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(0,2719696793371278),(-2152720621883098,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (2,1) .done (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done))) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,9656,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(0,7074237752028440),(0,10878787173485113),(-17221764975064777,0),(0,10878787173485113),(-34443529950129554,-17221764975064777),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR14L : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(0,7074237752028440),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-34443529950129554,-17221764975064777),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR14LL : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(0,7074237752028440),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-34443529950129554,-25832647462597166),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 8, 11, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(0,7074237752028440),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-25832647462597166,-17221764975064777),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR14LRL : Box := [(56593902016227524,66026219018932111),(282969510081137611,297117985585194491),(0,7074237752028440),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-25832647462597166,-17221764975064777),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 1, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(56593902016227524,66026219018932111),(297117985585194491,311266461089251372),(0,7074237752028440),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-25832647462597166,-17221764975064777),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 8, 1]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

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

def boxR14R : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(0,7074237752028440),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-34443529950129554,-17221764975064777),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨40791582512409088,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨20739140064876032,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨10526871460642816,[0, 2, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,9676,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(0,7074237752028440),(0,10878787173485113),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR15L : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(0,7074237752028440),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR15LL : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(0,7074237752028440),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR15LLL : Box := [(56593902016227524,66026219018932111),(282969510081137611,297117985585194491),(0,7074237752028440),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR15LLL : native3View.lookup (625,9676,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9676,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(56593902016227524,66026219018932111),(297117985585194491,311266461089251372),(0,7074237752028440),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR15LLR : native3View.lookup (625,9676,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,9676,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(0,7074237752028440),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(0,7074237752028440),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨40791582512409088,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨20739140064876032,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨10526871460642816,[0, 2, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,9676,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B204
