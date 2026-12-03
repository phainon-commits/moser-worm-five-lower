import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B060
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR00RLL : native3View.lookup (513,5976,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,5976,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (513,5976,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨39181924378083072,[10, 1, 3, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨29316009642977536,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2732082769552896,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨827577247314432,[4, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨39181924378083072,[10, 1, 3, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨29316009642977536,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2732082769552896,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨827577247314432,[4, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,5988,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨42964452803241728,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨10704984893974528,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨11693117192501248,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨6695039148210432,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,6021,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,6080,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨12814907823458304,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46427778391011328,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12814907823458304,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (513,6097,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6097,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (513,6097,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6097,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,6097,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨12814907823458304,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46427778391011328,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12814907823458304,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (513,6097,2,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6097,2,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (513,6097,3,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6097,3,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,6097,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,6125,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR07LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨64905546289740544,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨7152047748187392,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR07LRR : native3View.lookup (513,6125,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6125,0,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,6125,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR08LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1, 11]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR08LRR : native3View.lookup (513,6166,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6166,0,0),boxR08LRR,exactR08LRR,hit⟩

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

def boxR08R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,6166,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,6248,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR10RL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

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

theorem source_R10 : hybridView.lookup (513,6250,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,6255,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,6257,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13LL : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13LRL : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,6369,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14LL : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14RLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (513,6369,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6369,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14RRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done))

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (513,6369,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6369,1,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (513,6369,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15LLR : native3View.lookup (513,6375,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6375,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LRL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15LRR : native3View.lookup (513,6375,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6375,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,6375,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B060
