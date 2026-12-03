import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0513B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-3750414743385293,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-3074477761936569),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (513,760,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-3926419019702634,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2182331249001102),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 5, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (513,806,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-3404716994836453,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1537616102473073),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (513,809,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-1596157133021367,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-1255352095107701),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (513,972,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-21757574346970227,-19037877553598949),(-4305441243766195,-1809064264973351),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 3, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (513,977,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) (.branch (0,3) (.branch (2,0) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done) .done)) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨7265202149818624,[2, 1, 3, 4, 12, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨26758434615597568,[9, 2, 1, 3, 12]⟩,.terminal⟩,⟨⟨38033957272511744,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (513,1051,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-2791966597023647),(-16318180760227671,-12274072954486650),(-6066652060538958,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (513,2172,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-3229080932824647,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07L : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-3229080932824647,-2690900777353873),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07LL : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-3229080932824647,-2959990855089260),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-2959990855089260,-2690900777353873),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07LRL : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-2959990855089260,-2690900777353873),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit

def boxR07LRR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-2959990855089260,-2690900777353873),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (513,2820,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08L : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RL : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-538180155470775,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-538180155470775,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRL : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-538180155470775,0),(-16318180760227671,-14958332363542032),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRLL : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-538180155470775,0),(-16318180760227671,-14958332363542032),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RRLL : EfficientHigh.check ruleR08RRLL boxR08RRLL = true := by decide +kernel

theorem areaR08RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLL boxR08RRLL).symm.trans geometryR08RRLL) hit

def boxR08RRLR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-538180155470775,0),(-16318180760227671,-14958332363542032),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRLR : FullHigh.Rule := .corner [⟨⟨56307611299458816,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨15749982738469120,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR08RRLR : EfficientHigh.check ruleR08RRLR boxR08RRLR = true := by decide +kernel

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLR boxR08RRLR).symm.trans geometryR08RRLR) hit

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 7 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-538180155470775,0),(-14958332363542032,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRL : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-538180155470775,0),(-14958332363542032,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RRRL : EfficientHigh.check ruleR08RRRL boxR08RRRL = true := by decide +kernel

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRL boxR08RRRL).symm.trans geometryR08RRRL) hit

def boxR08RRRR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-538180155470775,0),(-14958332363542032,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRRL : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-538180155470775,0),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08RRRRL : EfficientHigh.check ruleR08RRRRL boxR08RRRRL = true := by decide +kernel

theorem areaR08RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRL boxR08RRRRL).symm.trans geometryR08RRRRL) hit

def boxR08RRRRR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-538180155470775,0),(-14958332363542032,-13598483966856393),(-1076360310941549,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRR : EfficientHigh.check ruleR08RRRRR boxR08RRRRR = true := by decide +kernel

theorem areaR08RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRR boxR08RRRRR).symm.trans geometryR08RRRRR) hit

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRR 6 hit with left | right
  · exact areaR08RRRRL p w left
  · exact areaR08RRRRR p w right

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 7 hit with left | right
  · exact areaR08RRRL p w left
  · exact areaR08RRRR p w right

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (513,2834,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-16318180760227671,-13598483966856393),(-2152720621883098,-602889316068714),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (513,2834,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-1076360310941549,-538180155470775),(-16318180760227671,-13598483966856393),(-2152720621883098,-1111300317714599),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (513,2834,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11L : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11LL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-6189071787913905),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit

def boxR11LR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6189071787913905,-5919981710178518),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11LRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-6189071787913905,-5919981710178518),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11LRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-6189071787913905,-5919981710178518),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11LRLL : EfficientHigh.check ruleR11LRLL boxR11LRLL = true := by decide +kernel

theorem areaR11LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLL boxR11LRLL).symm.trans geometryR11LRLL) hit

def boxR11LRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6189071787913905,-5919981710178518),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11LRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6189071787913905,-5919981710178518),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11LRLRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6189071787913905,-5919981710178518),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR11LRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 5, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11LRLRLL : EfficientHigh.check ruleR11LRLRLL boxR11LRLRLL = true := by decide +kernel

theorem areaR11LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLRLL boxR11LRLRLL).symm.trans geometryR11LRLRLL) hit

def boxR11LRLRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6189071787913905,-5919981710178518),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR11LRLRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6189071787913905,-5919981710178518),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR11LRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LRLRLRL : EfficientHigh.check ruleR11LRLRLRL boxR11LRLRLRL = true := by decide +kernel

theorem areaR11LRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLRLRL boxR11LRLRLRL).symm.trans geometryR11LRLRLRL) hit

def boxR11LRLRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6189071787913905,-5919981710178518),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11LRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LRLRLRR : EfficientHigh.check ruleR11LRLRLRR boxR11LRLRLRR = true := by decide +kernel

theorem areaR11LRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLRLRR boxR11LRLRLRR).symm.trans geometryR11LRLRLRR) hit

theorem areaR11LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLRLR 8 hit with left | right
  · exact areaR11LRLRLRL p w left
  · exact areaR11LRLRLRR p w right

theorem areaR11LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLRL 7 hit with left | right
  · exact areaR11LRLRLL p w left
  · exact areaR11LRLRLR p w right

def boxR11LRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6189071787913905,-5919981710178518),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11LRLRR : EfficientHigh.check ruleR11LRLRR boxR11LRLRR = true := by decide +kernel

theorem areaR11LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLRR boxR11LRLRR).symm.trans geometryR11LRLRR) hit

theorem areaR11LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLR 5 hit with left | right
  · exact areaR11LRLRL p w left
  · exact areaR11LRLRR p w right

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRL 3 hit with left | right
  · exact areaR11LRLL p w left
  · exact areaR11LRLR p w right

def boxR11LRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-6189071787913905,-5919981710178518),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-5919981710178518,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11RL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-5919981710178518,-5650891632443131),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11RLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-5919981710178518,-5650891632443131),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11RLLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-5919981710178518,-5650891632443131),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11RLLL : EfficientHigh.check ruleR11RLLL boxR11RLLL = true := by decide +kernel

theorem areaR11RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLL boxR11RLLL).symm.trans geometryR11RLLL) hit

def boxR11RLLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5919981710178518,-5650891632443131),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11RLLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5919981710178518,-5650891632443131),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11RLLRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5919981710178518,-5650891632443131),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR11RLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11RLLRLL : EfficientHigh.check ruleR11RLLRLL boxR11RLLRLL = true := by decide +kernel

theorem areaR11RLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLL boxR11RLLRLL).symm.trans geometryR11RLLRLL) hit

def boxR11RLLRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5919981710178518,-5650891632443131),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR11RLLRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5919981710178518,-5650891632443131),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR11RLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RLLRLRL : EfficientHigh.check ruleR11RLLRLRL boxR11RLLRLRL = true := by decide +kernel

theorem areaR11RLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLRL boxR11RLLRLRL).symm.trans geometryR11RLLRLRL) hit

def boxR11RLLRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5919981710178518,-5650891632443131),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11RLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RLLRLRR : EfficientHigh.check ruleR11RLLRLRR boxR11RLLRLRR = true := by decide +kernel

theorem areaR11RLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLRR boxR11RLLRLRR).symm.trans geometryR11RLLRLRR) hit

theorem areaR11RLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLRLR 8 hit with left | right
  · exact areaR11RLLRLRL p w left
  · exact areaR11RLLRLRR p w right

theorem areaR11RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLRL 7 hit with left | right
  · exact areaR11RLLRLL p w left
  · exact areaR11RLLRLR p w right

def boxR11RLLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5919981710178518,-5650891632443131),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11RLLRR : EfficientHigh.check ruleR11RLLRR boxR11RLLRR = true := by decide +kernel

theorem areaR11RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRR boxR11RLLRR).symm.trans geometryR11RLLRR) hit

theorem areaR11RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLR 5 hit with left | right
  · exact areaR11RLLRL p w left
  · exact areaR11RLLRR p w right

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLL 3 hit with left | right
  · exact areaR11RLLL p w left
  · exact areaR11RLLR p w right

def boxR11RLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-5919981710178518,-5650891632443131),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11RRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11RRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-5650891632443131,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11RRLL : EfficientHigh.check ruleR11RRLL boxR11RRLL = true := by decide +kernel

theorem areaR11RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLL boxR11RRLL).symm.trans geometryR11RRLL) hit

def boxR11RRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11RRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11RRLRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR11RRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11RRLRLL : EfficientHigh.check ruleR11RRLRLL boxR11RRLRLL = true := by decide +kernel

theorem areaR11RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRLL boxR11RRLRLL).symm.trans geometryR11RRLRLL) hit

def boxR11RRLRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR11RRLRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR11RRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLRLRL : EfficientHigh.check ruleR11RRLRLRL boxR11RRLRLRL = true := by decide +kernel

theorem areaR11RRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRLRL boxR11RRLRLRL).symm.trans geometryR11RRLRLRL) hit

def boxR11RRLRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR11RRLRLRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11RRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RRLRLRRL : EfficientHigh.check ruleR11RRLRLRRL boxR11RRLRLRRL = true := by decide +kernel

theorem areaR11RRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRLRRL boxR11RRLRLRRL).symm.trans geometryR11RRLRLRRL) hit

def boxR11RRLRLRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11RRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLRLRRR : EfficientHigh.check ruleR11RRLRLRRR boxR11RRLRLRRR = true := by decide +kernel

theorem areaR11RRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRLRRR boxR11RRLRLRRR).symm.trans geometryR11RRLRLRRR) hit

theorem areaR11RRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRLRR 6 hit with left | right
  · exact areaR11RRLRLRRL p w left
  · exact areaR11RRLRLRRR p w right

theorem areaR11RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRLR 8 hit with left | right
  · exact areaR11RRLRLRL p w left
  · exact areaR11RRLRLRR p w right

theorem areaR11RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRL 7 hit with left | right
  · exact areaR11RRLRLL p w left
  · exact areaR11RRLRLR p w right

def boxR11RRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5650891632443131,-5381801554707744),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11RRLRR : EfficientHigh.check ruleR11RRLRR boxR11RRLRR = true := by decide +kernel

theorem areaR11RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRR boxR11RRLRR).symm.trans geometryR11RRLRR) hit

theorem areaR11RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLR 5 hit with left | right
  · exact areaR11RRLRL p w left
  · exact areaR11RRLRR p w right

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRL 3 hit with left | right
  · exact areaR11RRLL p w left
  · exact areaR11RRLR p w right

def boxR11RRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-5650891632443131,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (513,2893,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-869153655253905,0),(-12238635570170754,-10878787173485114),(-2152720621883098,-636739091443971),(-5439393586742557,-4079545190056918),(-269090077735388,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (513,2972,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-323475186547544,0),(-13598483966856393,-11400539638667120),(-2152720621883098,-1188574881560873),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨41282400362864640,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨30775193675063296,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (513,2974,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨20228792297880832,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38810810594291200,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨13017991145755904,[0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-538180155470775,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (513,2981,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,-906516238338510),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done .done)) .done))) .done)

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (513,2982,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0513B000
