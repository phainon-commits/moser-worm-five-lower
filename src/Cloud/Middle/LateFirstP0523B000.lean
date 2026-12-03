import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0523B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,1549477503027657),(-16318180760227671,-10878787173485114),(-2302172395373402,0),(-10803419253577083,-5439393586742557),(0,4305441243766194)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (523,73,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-2687067313351054,0),(-5439393586742557,0),(0,4228953548846815)]

def boxR01L : Box := [(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-2687067313351054,0),(-5439393586742557,0),(0,4228953548846815)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-2687067313351054,0),(-5439393586742557,0),(0,4228953548846815)]

def boxR01RL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-2687067313351054,0),(-5439393586742557,0),(0,4228953548846815)]

def boxR01RLL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,538180155470774),(-16318180760227671,-10878787173485114),(-2687067313351054,0),(-5439393586742557,0),(0,4228953548846815)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit

def boxR01RLR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(538180155470774,1076360310941548),(-16318180760227671,-10878787173485114),(-2687067313351054,0),(-5439393586742557,0),(0,4228953548846815)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 1]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 4 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-2687067313351054,0),(-5439393586742557,0),(0,4228953548846815)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (523,73,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨57857659900378624,[1, 11, 4, 9, 0, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨14199934137549312,[1, 3, 4, 9, 0, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (523,231,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-2821429506073876,-264017583403087),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (523,289,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-3328758202657312,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (523,289,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(-17678029156913310,-16318180760227671),(0,538180155470774),(-14958332363542032,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,3979258735515997),(-17678029156913310,-16318180760227671),(0,538180155470774),(-14958332363542032,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3979258735515997,4421398595017775),(-17678029156913310,-16318180760227671),(0,538180155470774),(-14958332363542032,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨21771438341285632,[9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨16863811226629376,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨33422344470012928,[9, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (523,306,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,1076360310941548),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,538180155470774),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,269090077735387),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,269090077735387),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit

def boxR06LLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,269090077735387),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-20397725950284588),(0,269090077735387),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR06LLRL : EfficientHigh.check ruleR06LLRL boxR06LLRL = true := by decide +kernel

theorem areaR06LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLRL boxR06LLRL).symm.trans geometryR06LLRL) hit

def boxR06LLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(0,269090077735387),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06LLRR : EfficientHigh.check ruleR06LLRR boxR06LLRR = true := by decide +kernel

theorem areaR06LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLRR boxR06LLRR).symm.trans geometryR06LLRR) hit

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLR 3 hit with left | right
  · exact areaR06LLRL p w left
  · exact areaR06LLRR p w right

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(269090077735387,538180155470774),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(269090077735387,538180155470774),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-20397725950284588),(269090077735387,538180155470774),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR06LRLL : EfficientHigh.check ruleR06LRLL boxR06LRLL = true := by decide +kernel

theorem areaR06LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLL boxR06LRLL).symm.trans geometryR06LRLL) hit

def boxR06LRLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-20397725950284588,-19037877553598949),(269090077735387,538180155470774),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRLRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-20397725950284588,-19037877553598949),(269090077735387,538180155470774),(-19037877553598949,-17678029156913310),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LRLRL : EfficientHigh.check ruleR06LRLRL boxR06LRLRL = true := by decide +kernel

theorem areaR06LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRL boxR06LRLRL).symm.trans geometryR06LRLRL) hit

def boxR06LRLRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-20397725950284588,-19037877553598949),(269090077735387,538180155470774),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRLRRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-20397725950284588,-19037877553598949),(269090077735387,538180155470774),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR06LRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done))

theorem geometryR06LRLRRL : EfficientHigh.check ruleR06LRLRRL boxR06LRLRRL = true := by decide +kernel

theorem areaR06LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRRL boxR06LRLRRL).symm.trans geometryR06LRLRRL) hit

def boxR06LRLRRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-20397725950284588,-19037877553598949),(269090077735387,538180155470774),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06LRLRRR : EfficientHigh.check ruleR06LRLRRR boxR06LRLRRR = true := by decide +kernel

theorem areaR06LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRRR boxR06LRLRRR).symm.trans geometryR06LRLRRR) hit

theorem areaR06LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLRR 7 hit with left | right
  · exact areaR06LRLRRL p w left
  · exact areaR06LRLRRR p w right

theorem areaR06LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLR 5 hit with left | right
  · exact areaR06LRLRL p w left
  · exact areaR06LRLRR p w right

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRL 3 hit with left | right
  · exact areaR06LRLL p w left
  · exact areaR06LRLR p w right

def boxR06LRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(269090077735387,538180155470774),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-20397725950284588),(269090077735387,538180155470774),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR06LRRL : EfficientHigh.check ruleR06LRRL boxR06LRRL = true := by decide +kernel

theorem areaR06LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRL boxR06LRRL).symm.trans geometryR06LRRL) hit

def boxR06LRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(269090077735387,538180155470774),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(269090077735387,538180155470774),(-19037877553598949,-17678029156913310),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LRRRL : EfficientHigh.check ruleR06LRRRL boxR06LRRRL = true := by decide +kernel

theorem areaR06LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRL boxR06LRRRL).symm.trans geometryR06LRRRL) hit

def boxR06LRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(269090077735387,538180155470774),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(269090077735387,538180155470774),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR06LRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LRRRRL : EfficientHigh.check ruleR06LRRRRL boxR06LRRRRL = true := by decide +kernel

theorem areaR06LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRRL boxR06LRRRRL).symm.trans geometryR06LRRRRL) hit

def boxR06LRRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(269090077735387,538180155470774),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06LRRRRR : EfficientHigh.check ruleR06LRRRRR boxR06LRRRRR = true := by decide +kernel

theorem areaR06LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRRR boxR06LRRRRR).symm.trans geometryR06LRRRRR) hit

theorem areaR06LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRRRR 7 hit with left | right
  · exact areaR06LRRRRL p w left
  · exact areaR06LRRRRR p w right

theorem areaR06LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRRR 5 hit with left | right
  · exact areaR06LRRRL p w left
  · exact areaR06LRRRR p w right

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRR 3 hit with left | right
  · exact areaR06LRRL p w left
  · exact areaR06LRRR p w right

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(538180155470774,807270233206161),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(538180155470774,807270233206161),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-20397725950284588),(538180155470774,807270233206161),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 11]⟩,.terminal⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR06RLLL : EfficientHigh.check ruleR06RLLL boxR06RLLL = true := by decide +kernel

theorem areaR06RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLLL boxR06RLLL).symm.trans geometryR06RLLL) hit

def boxR06RLLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-20397725950284588,-19037877553598949),(538180155470774,807270233206161),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLLRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-20397725950284588,-19037877553598949),(538180155470774,807270233206161),(-19037877553598949,-17678029156913310),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RLLRL : EfficientHigh.check ruleR06RLLRL boxR06RLLRL = true := by decide +kernel

theorem areaR06RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLLRL boxR06RLLRL).symm.trans geometryR06RLLRL) hit

def boxR06RLLRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-20397725950284588,-19037877553598949),(538180155470774,807270233206161),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLLRRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-20397725950284588,-19037877553598949),(538180155470774,807270233206161),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR06RLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RLLRRL : EfficientHigh.check ruleR06RLLRRL boxR06RLLRRL = true := by decide +kernel

theorem areaR06RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLLRRL boxR06RLLRRL).symm.trans geometryR06RLLRRL) hit

def boxR06RLLRRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-20397725950284588,-19037877553598949),(538180155470774,807270233206161),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RLLRRR : EfficientHigh.check ruleR06RLLRRR boxR06RLLRRR = true := by decide +kernel

theorem areaR06RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLLRRR boxR06RLLRRR).symm.trans geometryR06RLLRRR) hit

theorem areaR06RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLLRR 7 hit with left | right
  · exact areaR06RLLRRL p w left
  · exact areaR06RLLRRR p w right

theorem areaR06RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLLR 5 hit with left | right
  · exact areaR06RLLRL p w left
  · exact areaR06RLLRR p w right

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLL 3 hit with left | right
  · exact areaR06RLLL p w left
  · exact areaR06RLLR p w right

def boxR06RLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(538180155470774,807270233206161),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-20397725950284588),(538180155470774,807270233206161),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-20397725950284588),(538180155470774,807270233206161),(-19037877553598949,-17678029156913310),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR06RLRLL : EfficientHigh.check ruleR06RLRLL boxR06RLRLL = true := by decide +kernel

theorem areaR06RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLL boxR06RLRLL).symm.trans geometryR06RLRLL) hit

def boxR06RLRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-20397725950284588),(538180155470774,807270233206161),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-20397725950284588),(538180155470774,807270233206161),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR06RLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RLRLRL : EfficientHigh.check ruleR06RLRLRL boxR06RLRLRL = true := by decide +kernel

theorem areaR06RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRL boxR06RLRLRL).symm.trans geometryR06RLRLRL) hit

def boxR06RLRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-20397725950284588),(538180155470774,807270233206161),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR06RLRLRR : EfficientHigh.check ruleR06RLRLRR boxR06RLRLRR = true := by decide +kernel

theorem areaR06RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRR boxR06RLRLRR).symm.trans geometryR06RLRLRR) hit

theorem areaR06RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLR 7 hit with left | right
  · exact areaR06RLRLRL p w left
  · exact areaR06RLRLRR p w right

theorem areaR06RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRL 5 hit with left | right
  · exact areaR06RLRLL p w left
  · exact areaR06RLRLR p w right

def boxR06RLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(538180155470774,807270233206161),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(538180155470774,807270233206161),(-19037877553598949,-17678029156913310),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RLRRL : EfficientHigh.check ruleR06RLRRL boxR06RLRRL = true := by decide +kernel

theorem areaR06RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRL boxR06RLRRL).symm.trans geometryR06RLRRL) hit

def boxR06RLRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(538180155470774,807270233206161),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(538180155470774,807270233206161),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR06RLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 6, 2, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRRRL : EfficientHigh.check ruleR06RLRRRL boxR06RLRRRL = true := by decide +kernel

theorem areaR06RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRRL boxR06RLRRRL).symm.trans geometryR06RLRRRL) hit

def boxR06RLRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(538180155470774,807270233206161),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RLRRRR : EfficientHigh.check ruleR06RLRRRR boxR06RLRRRR = true := by decide +kernel

theorem areaR06RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRRR boxR06RLRRRR).symm.trans geometryR06RLRRRR) hit

theorem areaR06RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRRR 7 hit with left | right
  · exact areaR06RLRRRL p w left
  · exact areaR06RLRRRR p w right

theorem areaR06RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRR 5 hit with left | right
  · exact areaR06RLRRL p w left
  · exact areaR06RLRRR p w right

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLR 3 hit with left | right
  · exact areaR06RLRL p w left
  · exact areaR06RLRR p w right

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(807270233206161,1076360310941548),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(807270233206161,1076360310941548),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(807270233206161,1076360310941548),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-20397725950284588),(807270233206161,1076360310941548),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-20397725950284588),(807270233206161,1076360310941548),(-19037877553598949,-17678029156913310),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRLL : EfficientHigh.check ruleR06RRRLL boxR06RRRLL = true := by decide +kernel

theorem areaR06RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLL boxR06RRRLL).symm.trans geometryR06RRRLL) hit

def boxR06RRRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-20397725950284588),(807270233206161,1076360310941548),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-20397725950284588),(807270233206161,1076360310941548),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR06RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRLRL : EfficientHigh.check ruleR06RRRLRL boxR06RRRLRL = true := by decide +kernel

theorem areaR06RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLRL boxR06RRRLRL).symm.trans geometryR06RRRLRL) hit

def boxR06RRRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-20397725950284588),(807270233206161,1076360310941548),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 11]⟩,.terminal⟩] .done

theorem geometryR06RRRLRR : EfficientHigh.check ruleR06RRRLRR boxR06RRRLRR = true := by decide +kernel

theorem areaR06RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLRR boxR06RRRLRR).symm.trans geometryR06RRRLRR) hit

theorem areaR06RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRLR 7 hit with left | right
  · exact areaR06RRRLRL p w left
  · exact areaR06RRRLRR p w right

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRL 5 hit with left | right
  · exact areaR06RRRLL p w left
  · exact areaR06RRRLR p w right

def boxR06RRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(807270233206161,1076360310941548),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(807270233206161,1076360310941548),(-19037877553598949,-17678029156913310),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRRRL : EfficientHigh.check ruleR06RRRRL boxR06RRRRL = true := by decide +kernel

theorem areaR06RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRL boxR06RRRRL).symm.trans geometryR06RRRRL) hit

def boxR06RRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(807270233206161,1076360310941548),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(807270233206161,1076360310941548),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR06RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRRL : EfficientHigh.check ruleR06RRRRRL boxR06RRRRRL = true := by decide +kernel

theorem areaR06RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRL boxR06RRRRRL).symm.trans geometryR06RRRRRL) hit

def boxR06RRRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(807270233206161,1076360310941548),(-17678029156913310,-16318180760227671),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RRRRRR : EfficientHigh.check ruleR06RRRRRR boxR06RRRRRR = true := by decide +kernel

theorem areaR06RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRR boxR06RRRRRR).symm.trans geometryR06RRRRRR) hit

theorem areaR06RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRR 7 hit with left | right
  · exact areaR06RRRRRL p w left
  · exact areaR06RRRRRR p w right

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRR 5 hit with left | right
  · exact areaR06RRRRL p w left
  · exact areaR06RRRRR p w right

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 3 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (523,312,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(57772941641565597,58362461454234633),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRLLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR07RRLLL : EfficientHigh.check ruleR07RRLLL boxR07RRLLL = true := by decide +kernel

theorem areaR07RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLL boxR07RRLLL).symm.trans geometryR07RRLLL) hit

def boxR07RRLLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRLLRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(538180155470774,807270233206161),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRLLRLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(538180155470774,807270233206161),(-16318180760227671,-13598483966856393),(-3136513585795703,-1568256792897852),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07RRLLRLL : EfficientHigh.check ruleR07RRLLRLL boxR07RRLLRLL = true := by decide +kernel

theorem areaR07RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLRLL boxR07RRLLRLL).symm.trans geometryR07RRLLRLL) hit

def boxR07RRLLRLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(538180155470774,807270233206161),(-16318180760227671,-13598483966856393),(-1568256792897852,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR07RRLLRLR : EfficientHigh.check ruleR07RRLLRLR boxR07RRLLRLR = true := by decide +kernel

theorem areaR07RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLRLR boxR07RRLLRLR).symm.trans geometryR07RRLLRLR) hit

theorem areaR07RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLLRL 6 hit with left | right
  · exact areaR07RRLLRLL p w left
  · exact areaR07RRLLRLR p w right

def boxR07RRLLRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(807270233206161,1076360310941548),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRLLRRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(807270233206161,1076360310941548),(-16318180760227671,-13598483966856393),(-3136513585795703,-1568256792897852),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07RRLLRRL : EfficientHigh.check ruleR07RRLLRRL boxR07RRLLRRL = true := by decide +kernel

theorem areaR07RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLRRL boxR07RRLLRRL).symm.trans geometryR07RRLLRRL) hit

def boxR07RRLLRRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(807270233206161,1076360310941548),(-16318180760227671,-13598483966856393),(-1568256792897852,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR07RRLLRRR : EfficientHigh.check ruleR07RRLLRRR boxR07RRLLRRR = true := by decide +kernel

theorem areaR07RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLRRR boxR07RRLLRRR).symm.trans geometryR07RRLLRRR) hit

theorem areaR07RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLLRR 6 hit with left | right
  · exact areaR07RRLLRRL p w left
  · exact areaR07RRLLRRR p w right

theorem areaR07RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLLR 4 hit with left | right
  · exact areaR07RRLLRL p w left
  · exact areaR07RRLLRR p w right

theorem areaR07RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLL 4 hit with left | right
  · exact areaR07RRLLL p w left
  · exact areaR07RRLLR p w right

def boxR07RRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR07RRLRL : EfficientHigh.check ruleR07RRLRL boxR07RRLRL = true := by decide +kernel

theorem areaR07RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRL boxR07RRLRL).symm.trans geometryR07RRLRL) hit

def boxR07RRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRLRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(538180155470774,807270233206161),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRLRRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(538180155470774,807270233206161),(-16318180760227671,-13598483966856393),(-3136513585795703,-1568256792897852),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07RRLRRLL : EfficientHigh.check ruleR07RRLRRLL boxR07RRLRRLL = true := by decide +kernel

theorem areaR07RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRRLL boxR07RRLRRLL).symm.trans geometryR07RRLRRLL) hit

def boxR07RRLRRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(538180155470774,807270233206161),(-16318180760227671,-13598483966856393),(-1568256792897852,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07RRLRRLR : EfficientHigh.check ruleR07RRLRRLR boxR07RRLRRLR = true := by decide +kernel

theorem areaR07RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRRLR boxR07RRLRRLR).symm.trans geometryR07RRLRRLR) hit

theorem areaR07RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLRRL 6 hit with left | right
  · exact areaR07RRLRRLL p w left
  · exact areaR07RRLRRLR p w right

def boxR07RRLRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(807270233206161,1076360310941548),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRLRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(807270233206161,1076360310941548),(-16318180760227671,-13598483966856393),(-3136513585795703,-1568256792897852),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07RRLRRRL : EfficientHigh.check ruleR07RRLRRRL boxR07RRLRRRL = true := by decide +kernel

theorem areaR07RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRRRL boxR07RRLRRRL).symm.trans geometryR07RRLRRRL) hit

def boxR07RRLRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(807270233206161,1076360310941548),(-16318180760227671,-13598483966856393),(-1568256792897852,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07RRLRRRR : EfficientHigh.check ruleR07RRLRRRR boxR07RRLRRRR = true := by decide +kernel

theorem areaR07RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRRRR boxR07RRLRRRR).symm.trans geometryR07RRLRRRR) hit

theorem areaR07RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLRRR 6 hit with left | right
  · exact areaR07RRLRRRL p w left
  · exact areaR07RRLRRRR p w right

theorem areaR07RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLRR 4 hit with left | right
  · exact areaR07RRLRRL p w left
  · exact areaR07RRLRRR p w right

theorem areaR07RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLR 4 hit with left | right
  · exact areaR07RRLRL p w left
  · exact areaR07RRLRR p w right

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRL 1 hit with left | right
  · exact areaR07RRLL p w left
  · exact areaR07RRLR p w right

def boxR07RRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-21757574346970227,-19037877553598949),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RRRL : EfficientHigh.check ruleR07RRRL boxR07RRRL = true := by decide +kernel

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRL boxR07RRRL).symm.trans geometryR07RRRL) hit

def boxR07RRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRRRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(1076360310941548,1345450388676935),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRRRLLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(1076360310941548,1345450388676935),(-16318180760227671,-13598483966856393),(-3136513585795703,-1568256792897852),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07RRRRLLL : EfficientHigh.check ruleR07RRRRLLL boxR07RRRRLLL = true := by decide +kernel

theorem areaR07RRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRLLL boxR07RRRRLLL).symm.trans geometryR07RRRRLLL) hit

def boxR07RRRRLLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(1076360310941548,1345450388676935),(-16318180760227671,-13598483966856393),(-1568256792897852,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRRRLLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-20397725950284588),(1076360310941548,1345450388676935),(-16318180760227671,-13598483966856393),(-1568256792897852,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RRRRLLRL : EfficientHigh.check ruleR07RRRRLLRL boxR07RRRRLLRL = true := by decide +kernel

theorem areaR07RRRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRLLRL boxR07RRRRLLRL).symm.trans geometryR07RRRRLLRL) hit

def boxR07RRRRLLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(1076360310941548,1345450388676935),(-16318180760227671,-13598483966856393),(-1568256792897852,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRRRLLRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(1076360310941548,1345450388676935),(-16318180760227671,-14958332363542032),(-1568256792897852,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRRRLLRRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(1076360310941548,1345450388676935),(-16318180760227671,-14958332363542032),(-1568256792897852,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR07RRRRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRRLLRRLL : EfficientHigh.check ruleR07RRRRLLRRLL boxR07RRRRLLRRLL = true := by decide +kernel

theorem areaR07RRRRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRLLRRLL boxR07RRRRLLRRLL).symm.trans geometryR07RRRRLLRRLL) hit

def boxR07RRRRLLRRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(1076360310941548,1345450388676935),(-16318180760227671,-14958332363542032),(-1568256792897852,0),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRRRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07RRRRLLRRLR : EfficientHigh.check ruleR07RRRRLLRRLR boxR07RRRRLLRRLR = true := by decide +kernel

theorem areaR07RRRRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRLLRRLR boxR07RRRRLLRRLR).symm.trans geometryR07RRRRLLRRLR) hit

theorem areaR07RRRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRRLLRRL 7 hit with left | right
  · exact areaR07RRRRLLRRLL p w left
  · exact areaR07RRRRLLRRLR p w right

def boxR07RRRRLLRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-20397725950284588,-19037877553598949),(1076360310941548,1345450388676935),(-14958332363542032,-13598483966856393),(-1568256792897852,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRRRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07RRRRLLRRR : EfficientHigh.check ruleR07RRRRLLRRR boxR07RRRRLLRRR = true := by decide +kernel

theorem areaR07RRRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRLLRRR boxR07RRRRLLRRR).symm.trans geometryR07RRRRLLRRR) hit

theorem areaR07RRRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRRLLRR 5 hit with left | right
  · exact areaR07RRRRLLRRL p w left
  · exact areaR07RRRRLLRRR p w right

theorem areaR07RRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRRLLR 3 hit with left | right
  · exact areaR07RRRRLLRL p w left
  · exact areaR07RRRRLLRR p w right

theorem areaR07RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRRLL 6 hit with left | right
  · exact areaR07RRRRLLL p w left
  · exact areaR07RRRRLLR p w right

def boxR07RRRRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(1345450388676935,1614540466412322),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR07RRRRLR : EfficientHigh.check ruleR07RRRRLR boxR07RRRRLR = true := by decide +kernel

theorem areaR07RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRLR boxR07RRRRLR).symm.trans geometryR07RRRRLR) hit

theorem areaR07RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRRL 4 hit with left | right
  · exact areaR07RRRRLL p w left
  · exact areaR07RRRRLR p w right

def boxR07RRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(1614540466412322,2152720621883097),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RRRRR : EfficientHigh.check ruleR07RRRRR boxR07RRRRR = true := by decide +kernel

theorem areaR07RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRR boxR07RRRRR).symm.trans geometryR07RRRRR) hit

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRR 4 hit with left | right
  · exact areaR07RRRRL p w left
  · exact areaR07RRRRR p w right

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 1 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 0 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (523,312,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨45691027013596416,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨26366567024331520,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (523,333,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (523,333,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR10RL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR10RLL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR10RLLL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10RLLLL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RLLLL : EfficientHigh.check ruleR10RLLLL boxR10RLLLL = true := by decide +kernel

theorem areaR10RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLLL boxR10RLLLL).symm.trans geometryR10RLLLL) hit

def boxR10RLLLR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 9]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR10RLLLR : EfficientHigh.check ruleR10RLLLR boxR10RLLLR = true := by decide +kernel

theorem areaR10RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLLR boxR10RLLLR).symm.trans geometryR10RLLLR) hit

theorem areaR10RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLLL 8 hit with left | right
  · exact areaR10RLLLL p w left
  · exact areaR10RLLLR p w right

def boxR10RLLR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RLLRL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RLLRL : EfficientHigh.check ruleR10RLLRL boxR10RLLRL = true := by decide +kernel

theorem areaR10RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLRL boxR10RLLRL).symm.trans geometryR10RLLRL) hit

def boxR10RLLRR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10RLLRR : EfficientHigh.check ruleR10RLLRR boxR10RLLRR = true := by decide +kernel

theorem areaR10RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLRR boxR10RLLRR).symm.trans geometryR10RLLRR) hit

theorem areaR10RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLLR 8 hit with left | right
  · exact areaR10RLLRL p w left
  · exact areaR10RLLRR p w right

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLL 7 hit with left | right
  · exact areaR10RLLL p w left
  · exact areaR10RLLR p w right

def boxR10RLR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(538180155470774,1076360310941548),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(1076360310941548,2152720621883097),(-10878787173485114,-8159090380113836),(-3262984751395432,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (523,345,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(0,4253505732863358)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,538180155470774),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(0,4253505732863358)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(0,4253505732863358)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨48165267555044864,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨23892326482883072,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (523,365,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-8159090380113836,-5439393586742557),(-3343491098334307,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-8159090380113836,-5439393586742557),(-3343491098334307,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-8159090380113836,-5439393586742557),(-3343491098334307,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,538180155470774),(-8159090380113836,-5439393586742557),(-3343491098334307,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(538180155470774,1076360310941548),(-8159090380113836,-5439393586742557),(-3343491098334307,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RRL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(538180155470774,1076360310941548),(-8159090380113836,-5439393586742557),(-3343491098334307,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(538180155470774,1076360310941548),(-8159090380113836,-5439393586742557),(-3343491098334307,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12, 9]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (523,367,8,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-8159090380113836,-5439393586742557),(-3343460113568870,0),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-8159090380113836,-5439393586742557),(-3343460113568870,0),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-8159090380113836,-5439393586742557),(-3343460113568870,0),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,538180155470774),(-8159090380113836,-5439393586742557),(-3343460113568870,0),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RLL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,538180155470774),(-8159090380113836,-5439393586742557),(-3343460113568870,0),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit

def boxR13RLR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,538180155470774),(-8159090380113836,-5439393586742557),(-3343460113568870,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(538180155470774,1076360310941548),(-8159090380113836,-5439393586742557),(-3343460113568870,0),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(538180155470774,1076360310941548),(-8159090380113836,-5439393586742557),(-3343460113568870,0),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit

def boxR13RRR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(538180155470774,1076360310941548),(-8159090380113836,-5439393586742557),(-3343460113568870,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (523,367,9,0) = some boxR13 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0523B000
