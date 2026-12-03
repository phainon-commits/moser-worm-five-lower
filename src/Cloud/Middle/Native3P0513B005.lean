import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (513,2738,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨22904531748571904,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13069413198806016,[2, 1, 3, 4, 0, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12649033561017344,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨9758032250749696,[9, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9461752499836928,[6, 2, 10, 1, 5, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4214830778946048,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,2771,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,3) .done .done))

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02RLL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR02RLR : native3View.lookup (513,2788,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2788,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (513,2788,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2788,1,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (513,2788,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RLL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR03RLL : native3View.lookup (513,2788,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2788,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR03RRL : native3View.lookup (513,2788,3,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2788,3,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,2788,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR04LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR04LRR : native3View.lookup (513,2793,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2793,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 5, 4, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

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

theorem source_R04 : hybridView.lookup (513,2793,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 5, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 5, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,2793,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR06L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR06LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR06LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR06LRR : native3View.lookup (513,2795,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2795,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR06RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR06RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR06RRR : native3View.lookup (513,2795,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2795,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (513,2795,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR07L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR07LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR07LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR07RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR07RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 4, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 4, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,2795,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR08L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR08LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR08LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR08LRR : native3View.lookup (513,2798,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2798,0,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR08RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 4, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR08RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR08RRR : native3View.lookup (513,2798,1,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2798,1,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,2798,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR09L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR09RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR09RRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,3) .done .done))

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (513,2802,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2802,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,2802,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done .done) .done))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,2802,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR11LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR11LRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR11LRL : native3View.lookup (513,2802,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2802,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,2802,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR12LRR : native3View.lookup (513,2805,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2805,0,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (513,2805,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR13LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR13RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR13RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR13RLR : native3View.lookup (513,2805,1,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2805,1,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (513,2805,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (513,2808,0,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,2808,0,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (513,2808,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR15L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR15LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (1,3) (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done) .done)) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,2808,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B005
