import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR00LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 3, 4, 0]⟩,(.rotate 8 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (2,1) (.branch (0,3) (.branch (1,0) (.branch (2,0) .done .done) .done) .done) .done) .done) .done))

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 3, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR00RRL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR00RRR : native3View.lookup (513,3061,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3061,0,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (513,3061,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 0]⟩,(.rotate 7 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done) .done))

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 3, 4, 0]⟩,(.rotate 7 .terminal)⟩] (.branch (1,0) .done (.branch (1,1) .done .done))

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR01LRL : native3View.lookup (513,3061,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3061,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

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

def boxR01R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 3, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR01RLR : native3View.lookup (513,3061,2,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3061,2,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR01RRL : native3View.lookup (513,3061,3,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3061,3,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR01RRR : native3View.lookup (513,3061,4,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3061,4,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (513,3061,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-19037877553598949,-16318180760227671),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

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

theorem source_R02 : hybridView.lookup (513,3064,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR03LLL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR03LLR : native3View.lookup (513,3064,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3064,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done (.branch (2,1) .done (.branch (0,1) .done .done))) .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR03RL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR03RRL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (513,3064,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3064,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (513,3064,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR04LLL : native3View.lookup (513,3064,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3064,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR04LLR : native3View.lookup (513,3064,3,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3064,3,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR04LRL : native3View.lookup (513,3064,4,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3064,4,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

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

def boxR04R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR04RLL : native3View.lookup (513,3064,5,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3064,5,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (513,3064,6,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3064,6,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR04RRL : native3View.lookup (513,3064,7,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3064,7,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR04RRR : native3View.lookup (513,3064,8,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3064,8,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (513,3064,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR05LL : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) .done .done))) .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,0) (.branch (1,3) .done (.branch (0,1) (.branch (0,3) (.branch (1,1) .done .done) .done) .done)) .done))

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR05RL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR05RLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR05RLL : native3View.lookup (513,3066,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3066,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) (.branch (1,0) .done .done) .done))) .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR05RRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR05RRL : native3View.lookup (513,3066,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3066,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR05RRR : native3View.lookup (513,3066,2,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3066,2,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,3066,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-11558711371827934,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-11558711371827934,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨23307147323989248,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6482000846424832,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11858170853370624,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4384879560641536,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨7297742484419328,[0, 6, 2, 1, 8, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18727652969082368,[10, 1, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-11558711371827934,-10878787173485114),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR06RL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-11558711371827934,-10878787173485114),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨23307147323989248,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6482000846424832,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11858170853370624,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4384879560641536,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨7297742484419328,[0, 6, 2, 1, 8, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18727652969082368,[10, 1, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-11558711371827934,-10878787173485114),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (513,3083,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨1012944038906112,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27090703841273344,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3235206097718784,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9032688748171264,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5049429457787136,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13931400983465984,[0, 6, 2, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12705220870605312,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR07RL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨1012944038906112,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27090703841273344,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3235206097718784,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9032688748171264,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5049429457787136,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13931400983465984,[0, 6, 2, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12705220870605312,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR07RRL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨1012944038906112,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27090703841273344,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3235206097718784,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9032688748171264,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5049429457787136,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13931400983465984,[0, 6, 2, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12705220870605312,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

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

theorem source_R07 : hybridView.lookup (513,3099,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4759469388399738,-4079545190056918),(-1076360310941549,0)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4759469388399738,-4079545190056918),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨16683092368437760,[2, 1, 3, 4, 0, 9]⟩,.terminal⟩,⟨⟨18400992927827456,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨9158561520845568,[0, 9, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨1061644395841280,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨13839477639675648,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12913825185300224,[0, 9, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4759469388399738,-4079545190056918),(-1076360310941549,0)]

def boxR08RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-4759469388399738,-4079545190056918),(-1076360310941549,0)]

def boxR08RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-3229080932824647),(-4759469388399738,-4079545190056918),(-1076360310941549,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-12238635570170754),(-3229080932824647,-2152720621883098),(-4759469388399738,-4079545190056918),(-1076360310941549,0)]

theorem exactR08RLR : native3View.lookup (513,3110,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3110,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-4759469388399738,-4079545190056918),(-1076360310941549,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) (.branch (2,1) .done (.branch (2,3) .done .done)) .done) .done))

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

theorem source_R08 : hybridView.lookup (513,3110,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (513,3112,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR10LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 4, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR10LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 5, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR10LRR : native3View.lookup (513,3112,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3112,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR10RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 0]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) (.branch (2,0) .done (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))) .done) .done))

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR10RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR10RRL : native3View.lookup (513,3112,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3112,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR10RRR : native3View.lookup (513,3112,2,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3112,2,0),boxR10RRR,exactR10RRR,hit⟩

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

theorem source_R10 : hybridView.lookup (513,3112,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨34410609010787328,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11939958322974208,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10389540616642560,[0, 9, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8193007580687872,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨7124478506835968,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (2,3) .done .done)))) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,3116,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨34410609010787328,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11939958322974208,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10389540616642560,[0, 9, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8193007580687872,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨7124478506835968,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-14958332363542032),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-14958332363542032,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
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

theorem source_R12 : hybridView.lookup (513,3116,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨34410609010787328,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11939958322974208,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10389540616642560,[0, 9, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8193007580687872,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨7124478506835968,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR13LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR13LRL : native3View.lookup (513,3116,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3116,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR13LRR : native3View.lookup (513,3116,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3116,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨34410609010787328,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11939958322974208,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10389540616642560,[0, 9, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8193007580687872,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨7124478506835968,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR13RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR13RRR : native3View.lookup (513,3116,2,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3116,2,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,3116,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR14LRL : native3View.lookup (513,3117,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3117,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR14LRR : native3View.lookup (513,3117,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3117,1,0),boxR14LRR,exactR14LRR,hit⟩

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

def boxR14R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR14RLL : native3View.lookup (513,3117,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3117,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR14RLR : native3View.lookup (513,3117,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3117,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR14RRL : native3View.lookup (513,3117,4,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3117,4,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (513,3117,5,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3117,5,0),boxR14RRR,exactR14RRR,hit⟩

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

theorem source_R14 : hybridView.lookup (513,3117,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR15RL : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,3118,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B010
