import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B062
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR00RLL : native3View.lookup (513,6457,6,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6457,6,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR00RLR : native3View.lookup (513,6457,7,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6457,7,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR00RRL : native3View.lookup (513,6457,8,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6457,8,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR00RRR : native3View.lookup (513,6457,9,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6457,9,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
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

theorem source_R00 : hybridView.lookup (513,6457,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01L : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,6458,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RL : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RLL : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RRL : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (513,6458,0,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6458,0,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,6458,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03LLR : native3View.lookup (513,6458,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6458,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03LRL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03LRL : native3View.lookup (513,6458,2,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6458,2,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (513,6458,3,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6458,3,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03RLR : native3View.lookup (513,6458,4,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6458,4,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03RRL : native3View.lookup (513,6458,5,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6458,5,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (513,6458,6,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6458,6,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,6458,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-7479166181771017,-6799241983428197),(-1076360310941549,0),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-7479166181771017,-6799241983428197),(-1076360310941549,0),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-7479166181771017,-6799241983428197),(-1076360310941549,0),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-1076360310941549,0),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-1076360310941549,0),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (513,6467,6,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6467,6,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-1076360310941549,0),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (513,6467,7,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6467,7,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-7479166181771017,-6799241983428197),(-1076360310941549,0),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,6467,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (513,6470,0,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6470,0,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,6470,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RRL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (513,6470,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6470,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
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

theorem source_R06 : hybridView.lookup (513,6470,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,6474,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08LRL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08LRL : native3View.lookup (513,6474,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6474,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,6474,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,6474,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR10LLR : native3View.lookup (513,6474,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6474,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR10LRL : native3View.lookup (513,6474,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6474,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR10LRR : native3View.lookup (513,6474,3,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6474,3,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,6474,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,3) .done .done) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,6474,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12LLL : native3View.lookup (513,6474,4,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6474,4,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12LLR : native3View.lookup (513,6474,5,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6474,5,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12LRL : native3View.lookup (513,6474,6,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6474,6,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12LRR : native3View.lookup (513,6474,7,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6474,7,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,6474,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR13LLR : native3View.lookup (513,6474,8,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6474,8,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR13LRL : native3View.lookup (513,6474,9,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6474,9,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (513,6474,10,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6474,10,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,6474,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(5305678314021330,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done))

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14LRL : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR14LRL : native3View.lookup (513,6503,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6503,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(5305678314021330,7074237752028440),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,6503,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,6503,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B062
