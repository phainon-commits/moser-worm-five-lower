import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B144
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RRL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR00RRR : native3View.lookup (513,8080,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,0,0),boxR00RRR,exactR00RRR,hit⟩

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

theorem source_R00 : hybridView.lookup (513,8080,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR01RLL : native3View.lookup (513,8080,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR01RLR : native3View.lookup (513,8080,2,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,2,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (513,8080,3,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,3,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR01RRR : native3View.lookup (513,8080,4,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,4,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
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

theorem source_R01 : hybridView.lookup (513,8080,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR02RLR : native3View.lookup (513,8080,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RRL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (513,8080,6,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,6,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (513,8080,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03RLL : native3View.lookup (513,8080,7,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,7,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03RLR : native3View.lookup (513,8080,8,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,8,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03RRL : native3View.lookup (513,8080,9,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,9,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (513,8080,10,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,10,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,8080,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,8080,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR05RLL : native3View.lookup (513,8080,11,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,11,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR05RLR : native3View.lookup (513,8080,12,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,12,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (513,8080,13,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,13,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (513,8080,14,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,14,0),boxR05RRR,exactR05RRR,hit⟩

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

theorem source_R05 : hybridView.lookup (513,8080,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR06RLL : native3View.lookup (513,8080,15,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,15,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR06RLR : native3View.lookup (513,8080,16,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,16,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (513,8080,17,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,17,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (513,8080,18,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8080,18,0),boxR06RRR,exactR06RRR,hit⟩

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

theorem source_R06 : hybridView.lookup (513,8080,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR07LLL : native3View.lookup (513,8081,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8081,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR07LLR : native3View.lookup (513,8081,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8081,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR07RLL : native3View.lookup (513,8081,2,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8081,2,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (513,8081,3,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8081,3,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,8081,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08L : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RL : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RLL : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (513,8082,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8082,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (513,8082,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09LLL : native3View.lookup (513,8082,1,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8082,1,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09LLR : native3View.lookup (513,8082,2,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8082,2,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09LRL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09LRR : native3View.lookup (513,8082,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8082,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09RLL : native3View.lookup (513,8082,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8082,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09RLR : native3View.lookup (513,8082,5,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8082,5,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (513,8082,6,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8082,6,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (513,8082,7,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8082,7,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,8082,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,8082,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11LL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11LLL : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR11LLL : native3View.lookup (513,8083,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8083,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done))

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨42062328833584384,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨29995265204343552,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RL : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RLL : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR11RLL : native3View.lookup (513,8083,1,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8083,1,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done (.branch (0,1) (.branch (0,3) (.branch (2,0) .done .done) .done) .done))) .done))

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨42062328833584384,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨29995265204343552,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,8083,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12LLL : native3View.lookup (513,8083,2,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8083,2,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12LLR : native3View.lookup (513,8083,3,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8083,3,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨42062328833584384,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨29995265204343552,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12RLL : native3View.lookup (513,8083,4,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8083,4,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12RLR : native3View.lookup (513,8083,5,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8083,5,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨42062328833584384,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨29995265204343552,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,8083,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨42062328833584384,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨29995265204343552,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR13RLL : native3View.lookup (513,8083,6,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8083,6,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨42062328833584384,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨29995265204343552,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,8083,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14LL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14LRL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR14LRL : native3View.lookup (513,8108,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8108,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR14LRR : native3View.lookup (513,8108,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8108,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (513,8108,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8108,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,8108,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15LRL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15LRL : native3View.lookup (513,8108,3,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8108,3,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15LRR : native3View.lookup (513,8108,4,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8108,4,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) (.branch (2,3) (.branch (2,1) .done .done) .done) .done) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,8108,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B144
