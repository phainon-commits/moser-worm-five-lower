import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B046
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(311266461089251372,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,(.cut 0 2 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (513,4652,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR01L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR01RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR01RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨9600583464709120,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨8442653932792320,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3649356229211648,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨47517432930404608,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2847567480810240,[4, 12, 0, 6, 2, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR01RRR : native3View.lookup (513,4679,0,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4679,0,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (513,4679,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,4680,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR03LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR03LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (513,4680,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4680,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR03RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR03RRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR03RRL : native3View.lookup (513,4680,1,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4680,1,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (513,4680,2,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4680,2,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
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

theorem source_R03 : hybridView.lookup (513,4680,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR04LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR04LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (513,4680,3,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4680,3,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (513,4680,4,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4680,4,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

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

theorem source_R04 : hybridView.lookup (513,4680,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR05LL : Box := [(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR05LLL : Box := [(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR05LLL : native3View.lookup (513,4683,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4683,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,4683,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR06LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR06LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (513,4683,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4683,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR06RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR06RRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (513,4683,2,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4683,2,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (513,4683,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4683,3,0),boxR06RRR,exactR06RRR,hit⟩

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

theorem source_R06 : hybridView.lookup (513,4683,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR07LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR07LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR07LRL : native3View.lookup (513,4683,4,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4683,4,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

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

def boxR07R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR07RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R07 : hybridView.lookup (513,4683,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,60131020892241743),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR08L : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR08LL : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR08LRL : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR08LRL : native3View.lookup (513,4716,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4716,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR08RL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR08RLL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR08RRL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR08RRL : native3View.lookup (513,4716,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4716,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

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

theorem source_R08 : hybridView.lookup (513,4716,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,60131020892241743),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR09L : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,1) .done (.branch (1,1) .done .done)) .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR09RL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR09RLL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR09RLR : native3View.lookup (513,4716,2,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4716,2,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (513,4716,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR10L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR10LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR10LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR10LRR : native3View.lookup (513,4716,3,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4716,3,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR10RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR10RRL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (513,4716,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR11L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR11LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR11LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR11LLL : native3View.lookup (513,4716,4,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4716,4,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR11LLR : native3View.lookup (513,4716,5,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4716,5,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR11LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR11LRL : native3View.lookup (513,4716,6,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4716,6,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR11LRR : native3View.lookup (513,4716,7,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4716,7,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR11RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR11RLL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR11RLR : native3View.lookup (513,4716,8,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4716,8,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,4716,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR12L : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨22781953457438464,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18001678904461568,[5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13700087083326464,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨12823018303144704,[4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4750856289556736,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,4717,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR13L : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR13RL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR13RRL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR13RRL : native3View.lookup (513,4718,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4718,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,4718,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR14L : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR14RL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR14RLL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,4718,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR15L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR15LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR15LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR15LRR : native3View.lookup (513,4718,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4718,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done .done))))

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,4718,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B046
