import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0515B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-1981774068091279,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-1461795660874484),(-4589488338814033,-4419507289228328),(0,1076360310941548)]

def boxR00L : Box := [(59541501079572706,59836260985907224),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-1981774068091279,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-1461795660874484),(-4589488338814033,-4419507289228328),(0,1076360310941548)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨42385119948962048,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨29672474088965888,[2, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(59836260985907224,60131020892241743),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-1981774068091279,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-1461795660874484),(-4589488338814033,-4419507289228328),(0,1076360310941548)]

def boxR00RL : Box := [(59836260985907224,60131020892241743),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-10878787173485114,-10538825074313705),(-1981774068091279,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-1461795660874484),(-4589488338814033,-4419507289228328),(0,1076360310941548)]

def boxR00RLL : Box := [(59836260985907224,60131020892241743),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-10878787173485114,-10538825074313705),(-1981774068091279,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-1461795660874484),(-4589488338814033,-4504497814021181),(0,1076360310941548)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨36473708122619648,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨30411330762137600,[2, 1, 5, 4, 12, 0]⟩,.terminal⟩,⟨⟨5172555153170688,[2, 1, 5, 4, 12, 9]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(59836260985907224,60131020892241743),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-10878787173485114,-10538825074313705),(-1981774068091279,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-1461795660874484),(-4504497814021181,-4419507289228328),(0,1076360310941548)]

def boxR00RLRL : Box := [(59836260985907224,60131020892241743),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-10878787173485114,-10538825074313705),(-1981774068091279,-1076360310941549),(-12238635570170754,-11558711371827934),(-2152720621883098,-1461795660874484),(-4504497814021181,-4419507289228328),(0,1076360310941548)]

def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := by decide +kernel

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit

def boxR00RLRR : Box := [(59836260985907224,60131020892241743),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-10878787173485114,-10538825074313705),(-1981774068091279,-1076360310941549),(-11558711371827934,-10878787173485114),(-2152720621883098,-1461795660874484),(-4504497814021181,-4419507289228328),(0,1076360310941548)]

def ruleR00RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRR : EfficientHigh.check ruleR00RLRR boxR00RLRR = true := by decide +kernel

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRR boxR00RLRR).symm.trans geometryR00RLRR) hit

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 5 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(59836260985907224,60131020892241743),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-10538825074313705,-10198862975142295),(-1981774068091279,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-1461795660874484),(-4589488338814033,-4419507289228328),(0,1076360310941548)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (515,1565,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-7479166181771017),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-812104937478136),(-4759469388399738,-4079545190056918),(0,2152720621883097)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12, 9]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (515,1597,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,60131020892241743),(332489174345336692,334257733783343802),(3316048946263331,3537118876014220),(-7139204082599607,-6799241983428197),(-538180155470775,0),(-10878787173485114,-10198862975142295),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def boxR02L : Box := [(58951981266903670,60131020892241743),(332489174345336692,333373454064340247),(3316048946263331,3537118876014220),(-7139204082599607,-6799241983428197),(-538180155470775,0),(-10878787173485114,-10198862975142295),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def boxR02LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,333373454064340247),(3316048946263331,3537118876014220),(-7139204082599607,-6799241983428197),(-538180155470775,-269090077735388),(-10878787173485114,-10198862975142295),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨12466061428219136,[12, 0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19921606502566656,[12, 0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2687805748001792,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7322502562760704,[12, 0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10559286679526912,[12, 0, 6, 2, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14108717061538048,[12, 0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4991614055314688,[12, 0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit

def boxR02LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,333373454064340247),(3316048946263331,3537118876014220),(-7139204082599607,-6799241983428197),(-269090077735388,0),(-10878787173485114,-10198862975142295),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def boxR02LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,333373454064340247),(3316048946263331,3537118876014220),(-7139204082599607,-6969223033013902),(-269090077735388,0),(-10878787173485114,-10198862975142295),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨12466061428219136,[12, 0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19921606502566656,[12, 0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2687805748001792,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7322502562760704,[12, 0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10559286679526912,[12, 0, 6, 2, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14108717061538048,[12, 0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4991614055314688,[12, 0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done .done))

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit

def boxR02LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,333373454064340247),(3316048946263331,3537118876014220),(-6969223033013902,-6799241983428197),(-269090077735388,0),(-10878787173485114,-10198862975142295),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def boxR02LRRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,333373454064340247),(3316048946263331,3537118876014220),(-6969223033013902,-6799241983428197),(-269090077735388,0),(-10878787173485114,-10198862975142295),(-1076360310941549,-538180155470775),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def ruleR02LRRL : FullHigh.Rule := .corner [⟨⟨12466061428219136,[12, 0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19921606502566656,[12, 0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2687805748001792,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7322502562760704,[12, 0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10559286679526912,[12, 0, 6, 2, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14108717061538048,[12, 0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4991614055314688,[12, 0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (1,3) .done .done) .done))

theorem geometryR02LRRL : EfficientHigh.check ruleR02LRRL boxR02LRRL = true := by decide +kernel

theorem areaR02LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRL boxR02LRRL).symm.trans geometryR02LRRL) hit

def boxR02LRRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,333373454064340247),(3316048946263331,3537118876014220),(-6969223033013902,-6799241983428197),(-269090077735388,0),(-10878787173485114,-10198862975142295),(-538180155470775,0),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def ruleR02LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LRRR : EfficientHigh.check ruleR02LRRR boxR02LRRR = true := by decide +kernel

theorem areaR02LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRR boxR02LRRR).symm.trans geometryR02LRRR) hit

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRR 6 hit with left | right
  · exact areaR02LRRL p w left
  · exact areaR02LRRR p w right

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(58951981266903670,60131020892241743),(333373454064340247,334257733783343802),(3316048946263331,3537118876014220),(-7139204082599607,-6799241983428197),(-538180155470775,0),(-10878787173485114,-10198862975142295),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨12466061428219136,[12, 0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19921606502566656,[12, 0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2687805748001792,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7322502562760704,[12, 0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10559286679526912,[12, 0, 6, 2, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14108717061538048,[12, 0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4991614055314688,[12, 0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : tailAdaptiveView.lookup (515,1603,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]

def boxR03L : Box := [(58951981266903670,59541501079572706),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨39308479956567808,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32749114081360128,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]

def boxR03RL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,2152720621883097)]

def boxR03RLL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def boxR03RLLL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def ruleR03RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLLL : EfficientHigh.check ruleR03RLLL boxR03RLLL = true := by decide +kernel

theorem areaR03RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLL boxR03RLLL).symm.trans geometryR03RLLL) hit

def boxR03RLLR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def ruleR03RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RLLR : EfficientHigh.check ruleR03RLLR boxR03RLLR = true := by decide +kernel

theorem areaR03RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLR boxR03RLLR).symm.trans geometryR03RLLR) hit

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLL 4 hit with left | right
  · exact areaR03RLLL p w left
  · exact areaR03RLLR p w right

def boxR03RLR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1614540466412322,2152720621883097)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2379734694199870,-2039772595028460),(1076360310941548,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨39308479956567808,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32749114081360128,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (515,1623,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]

def boxR04L : Box := [(58951981266903670,59541501079572706),(336026293221350912,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨39308479956567808,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32749114081360128,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]

def boxR04RL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,2152720621883097)]

def boxR04RLL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def boxR04RLLL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def ruleR04RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR04RLLL : EfficientHigh.check ruleR04RLLL boxR04RLLL = true := by decide +kernel

theorem areaR04RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLL boxR04RLLL).symm.trans geometryR04RLLL) hit

def boxR04RLLR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def boxR04RLLRL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,1768559438007110),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def boxR04RLLRLL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,1768559438007110),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2549715743785575),(1076360310941548,1614540466412322)]

def boxR04RLLRLLL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,1768559438007110),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2549715743785575),(1076360310941548,1345450388676935)]

def ruleR04RLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RLLRLLL : EfficientHigh.check ruleR04RLLRLLL boxR04RLLRLLL = true := by decide +kernel

theorem areaR04RLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLRLLL boxR04RLLRLLL).symm.trans geometryR04RLLRLLL) hit

def boxR04RLLRLLR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,1768559438007110),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2549715743785575),(1345450388676935,1614540466412322)]

def ruleR04RLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RLLRLLR : EfficientHigh.check ruleR04RLLRLLR boxR04RLLRLLR = true := by decide +kernel

theorem areaR04RLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLRLLR boxR04RLLRLLR).symm.trans geometryR04RLLRLLR) hit

theorem areaR04RLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLLRLL 8 hit with left | right
  · exact areaR04RLLRLLL p w left
  · exact areaR04RLLRLLR p w right

def boxR04RLLRLR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,1768559438007110),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2549715743785575,-2379734694199870),(1076360310941548,1614540466412322)]

def ruleR04RLLRLR : FullHigh.Rule := .corner [⟨⟨41214370085251584,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨30843223952676352,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR04RLLRLR : EfficientHigh.check ruleR04RLLRLR boxR04RLLRLR = true := by decide +kernel

theorem areaR04RLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLRLR boxR04RLLRLR).symm.trans geometryR04RLLRLR) hit

theorem areaR04RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLLRL 7 hit with left | right
  · exact areaR04RLLRLL p w left
  · exact areaR04RLLRLR p w right

def boxR04RLLRR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def ruleR04RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RLLRR : EfficientHigh.check ruleR04RLLRR boxR04RLLRR = true := by decide +kernel

theorem areaR04RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLRR boxR04RLLRR).symm.trans geometryR04RLLRR) hit

theorem areaR04RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLLR 2 hit with left | right
  · exact areaR04RLLRL p w left
  · exact areaR04RLLRR p w right

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLL 4 hit with left | right
  · exact areaR04RLLL p w left
  · exact areaR04RLLR p w right

def boxR04RLR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1614540466412322,2152720621883097)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨39308479956567808,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32749114081360128,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) (.branch (2,3) (.branch (2,1) .done .done) .done) .done))

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2379734694199870,-2039772595028460),(1076360310941548,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨39308479956567808,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32749114081360128,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (515,1623,7,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]

def boxR05L : Box := [(58951981266903670,59541501079572706),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨39308479956567808,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32749114081360128,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]

def boxR05RL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,2152720621883097)]

def boxR05RLL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def boxR05RLLL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def ruleR05RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RLLL : EfficientHigh.check ruleR05RLLL boxR05RLLL = true := by decide +kernel

theorem areaR05RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLL boxR05RLLL).symm.trans geometryR05RLLL) hit

def boxR05RLLR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def ruleR05RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR05RLLR : EfficientHigh.check ruleR05RLLR boxR05RLLR = true := by decide +kernel

theorem areaR05RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLR boxR05RLLR).symm.trans geometryR05RLLR) hit

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLL 4 hit with left | right
  · exact areaR05RLLL p w left
  · exact areaR05RLLR p w right

def boxR05RLR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1614540466412322,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨39308479956567808,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32749114081360128,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2379734694199870,-2039772595028460),(1076360310941548,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨39308479956567808,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32749114081360128,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (515,1623,28,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(58951981266903670,59541501079572706),(336026293221350912,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨39308479956567808,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32749114081360128,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]

def boxR06RL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,2152720621883097)]

def boxR06RLL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def boxR06RLLL : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def ruleR06RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR06RLLL : EfficientHigh.check ruleR06RLLL boxR06RLLL = true := by decide +kernel

theorem areaR06RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLLL boxR06RLLL).symm.trans geometryR06RLLL) hit

def boxR06RLLR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1076360310941548,1614540466412322)]

def ruleR06RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR06RLLR : EfficientHigh.check ruleR06RLLR boxR06RLLR = true := by decide +kernel

theorem areaR06RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLLR boxR06RLLR).symm.trans geometryR06RLLR) hit

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLL 4 hit with left | right
  · exact areaR06RLLL p w left
  · exact areaR06RLLR p w right

def boxR06RLR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2379734694199870),(1614540466412322,2152720621883097)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨39308479956567808,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32749114081360128,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(59541501079572706,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2379734694199870,-2039772595028460),(1076360310941548,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨39308479956567808,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32749114081360128,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (515,1623,29,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-367412304512169),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨46510597202903296,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨25546996835024640,[0, 2, 7, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (515,1623,30,0) = some boxR07 := by native_decide

def boxR08 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(0,1076360310941548)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨37799560333025024,[7, 1, 8, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨23657499089926656,[2, 7, 1, 5, 4, 12, 0]⟩,.terminal⟩,⟨⟨10600534614976256,[0, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (515,1627,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1146767065500067),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (515,1653,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR10L : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(0,1768559438007110),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨25598466532883968,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨36703773913518336,[12, 0, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9755353591525632,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR10RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,2652839157010665),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨25598466532883968,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨36703773913518336,[12, 0, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9755353591525632,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR10RRL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1345450388676937),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR10RRLL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1345450388676937),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR10RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RRLL : EfficientHigh.check ruleR10RRLL boxR10RRLL = true := by decide +kernel

theorem areaR10RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLL boxR10RRLL).symm.trans geometryR10RRLL) hit

def boxR10RRLR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1345450388676937),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR10RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR10RRLR : EfficientHigh.check ruleR10RRLR boxR10RRLR = true := by decide +kernel

theorem areaR10RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLR boxR10RRLR).symm.trans geometryR10RRLR) hit

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRL 6 hit with left | right
  · exact areaR10RRLL p w left
  · exact areaR10RRLR p w right

def boxR10RRR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-5439393586742557,-4759469388399738),(-1345450388676937,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨25598466532883968,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨36703773913518336,[12, 0, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9755353591525632,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (515,1653,16,0) = some boxR10 := by native_decide

def boxR11 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1224693029996444),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (515,1654,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1316107455520780),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (515,1654,19,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-951918287189927),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (515,1655,13,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,-1247159146665589),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (515,1655,14,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3617867681456285),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (515,1690,9,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0515B001
