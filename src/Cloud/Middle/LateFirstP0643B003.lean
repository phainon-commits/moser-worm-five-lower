import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0643B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-5342094938089083,-768675104975536),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 5, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (643,4445,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2641311461712910,0),(-4079545190056918,-2719696793371279),(4305441243766194,6438462760591203)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (643,4506,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(57772941641565597,58362461454234633),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02RL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02RLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit

def boxR02RLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02RLRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-27196967933712784,-25837119537027145),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR02RLRL : EfficientHigh.check ruleR02RLRL boxR02RLRL = true := by decide +kernel

theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRL boxR02RLRL).symm.trans geometryR02RLRL) hit

def boxR02RLRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-25837119537027145,-24477271140341506),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02RLRRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-25837119537027145,-24477271140341506),(-538180155470775,0),(-21757574346970227,-20397725950284588),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR02RLRRL : EfficientHigh.check ruleR02RLRRL boxR02RLRRL = true := by decide +kernel

theorem areaR02RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRL boxR02RLRRL).symm.trans geometryR02RLRRL) hit

def boxR02RLRRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-25837119537027145,-24477271140341506),(-538180155470775,0),(-20397725950284588,-19037877553598949),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02RLRRRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-25837119537027145,-24477271140341506),(-538180155470775,0),(-20397725950284588,-19037877553598949),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02RLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 9, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RLRRRL : EfficientHigh.check ruleR02RLRRRL boxR02RLRRRL = true := by decide +kernel

theorem areaR02RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRL boxR02RLRRRL).symm.trans geometryR02RLRRRL) hit

def boxR02RLRRRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-25837119537027145,-24477271140341506),(-538180155470775,0),(-20397725950284588,-19037877553598949),(-1076360310941549,0),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 9, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRRR : EfficientHigh.check ruleR02RLRRRR boxR02RLRRRR = true := by decide +kernel

theorem areaR02RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRR boxR02RLRRRR).symm.trans geometryR02RLRRRR) hit

theorem areaR02RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRR 6 hit with left | right
  · exact areaR02RLRRRL p w left
  · exact areaR02RLRRRR p w right

theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRR 5 hit with left | right
  · exact areaR02RLRRL p w left
  · exact areaR02RLRRR p w right

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 3 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-538180155470775,0),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 9, 8, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (643,4683,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,5996487419496407)]

def boxR03L : Box := [(57772941641565597,58362461454234633),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,5996487419496407)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,5996487419496407)]

def boxR03RL : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1076360310941549,-807270233206162),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,5996487419496407)]

def boxR03RLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1076360310941549,-807270233206162),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,5996487419496407)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1076360310941549,-807270233206162),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,5996487419496407)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 9, 8, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-807270233206162,-538180155470775),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,5996487419496407)]

def boxR03RRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-807270233206162,-538180155470775),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,5996487419496407)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-807270233206162,-538180155470775),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,5996487419496407)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 9, 8, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (643,4683,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-3038274585540034,-38323110813131),(-6799241983428197,-5439393586742557),(4305441243766194,6430497514146250)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-3038274585540034,-38323110813131),(-6799241983428197,-5439393586742557),(4305441243766194,5367969378956222)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-3038274585540034,-38323110813131),(-6799241983428197,-5439393586742557),(4305441243766194,4836705311361208)]

def boxR04LLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-3038274585540034,-38323110813131),(-6799241983428197,-5439393586742557),(4305441243766194,4836705311361208)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨24584159319483648,[0, 2, 1, 9, 10]⟩,.terminal⟩,⟨⟨28874905199343360,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨18598529519100928,[4, 0, 2, 1, 9]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit

def boxR04LLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-1614540466412324,-1076360310941549),(-16318180760227671,-10878787173485114),(-3038274585540034,-38323110813131),(-6799241983428197,-5439393586742557),(4305441243766194,4836705311361208)]

def boxR04LLRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-24477271140341506),(-1614540466412324,-1076360310941549),(-16318180760227671,-10878787173485114),(-3038274585540034,-38323110813131),(-6799241983428197,-5439393586742557),(4305441243766194,4836705311361208)]

def ruleR04LLRL : FullHigh.Rule := .corner [⟨⟨24584159319483648,[0, 2, 1, 9, 10]⟩,.terminal⟩,⟨⟨28874905199343360,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨18598529519100928,[4, 0, 2, 1, 9]⟩,.terminal⟩] .done

theorem geometryR04LLRL : EfficientHigh.check ruleR04LLRL boxR04LLRL = true := by decide +kernel

theorem areaR04LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLRL boxR04LLRL).symm.trans geometryR04LLRL) hit

def boxR04LLRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1614540466412324,-1076360310941549),(-16318180760227671,-10878787173485114),(-3038274585540034,-38323110813131),(-6799241983428197,-5439393586742557),(4305441243766194,4836705311361208)]

def ruleR04LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 1, 8, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LLRR : EfficientHigh.check ruleR04LLRR boxR04LLRR = true := by decide +kernel

theorem areaR04LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLRR boxR04LLRR).symm.trans geometryR04LLRR) hit

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLR 3 hit with left | right
  · exact areaR04LLRL p w left
  · exact areaR04LLRR p w right

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 4 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-3038274585540034,-38323110813131),(-6799241983428197,-5439393586742557),(4836705311361208,5367969378956222)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨24584159319483648,[0, 2, 1, 9, 10]⟩,.terminal⟩,⟨⟨28874905199343360,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨18598529519100928,[4, 0, 2, 1, 9]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-3038274585540034,-38323110813131),(-6799241983428197,-5439393586742557),(5367969378956222,6430497514146250)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨24584159319483648,[0, 2, 1, 9, 10]⟩,.terminal⟩,⟨⟨28874905199343360,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨18598529519100928,[4, 0, 2, 1, 9]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (643,4699,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR05L : Box := [(57772941641565597,58362461454234633),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR05RL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 9, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (643,4829,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-3767426100185767,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR06L : Box := [(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-3767426100185767,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-3767426100185767,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR06RL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(-3767426100185767,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-13598483966856393,-10878787173485114),(-3767426100185767,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR06RRL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-13598483966856393,-10878787173485114),(-3767426100185767,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 9, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-13598483966856393,-10878787173485114),(-3767426100185767,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (643,4829,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR07L : Box := [(57772941641565597,58362461454234633),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR07RL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 5, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (643,5117,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR08L : Box := [(57772941641565597,58362461454234633),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR08RL : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR08RLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit

def boxR08RLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 5, 4, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-807270233206162,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR08RRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-807270233206162,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 5, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-807270233206162,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 5, 4, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (643,5117,1,0) = some boxR08 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0643B003
