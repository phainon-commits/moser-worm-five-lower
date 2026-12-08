import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0515B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-616784902502988),(-1359848396685640,0),(0,1076360310941548)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-3224182457581948,-2152720621883098),(-2719696793371279,-1359848396685640),(0,944819173025312)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨24671409901397760,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨9599533637790464,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨37786650498739712,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-3414512504169969,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨25171661187878400,[7, 1, 11, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨5950775552407808,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨38516979438161920,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨2418177859479808,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-1141003178552973),(-4079545190056918,-2719696793371279),(0,1076360310941548)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR04 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-696957622781467),(-1359848396685640,0),(0,1076360310941548)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨29249643075707648,[11, 5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨42807950962220288,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-2152720621883098,-685413275640651),(-4079545190056918,-2719696793371279),(0,1076360310941548)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR06 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-3224124811506717,-2152720621883098),(-1359848396685640,0),(0,964107549797384)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR07 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-3505297866898355,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-8159090380113836,-6799241983428197),(-3412730519869411,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done
def boxR09 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-830184908398192),(-4079545190056918,-2719696793371279),(0,1076360310941548)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨3630422566109952,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨29885990509706240,[0, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨18984939786814464,[2, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨19556241175297280,[1, 8, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done
def boxR10 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-514212358541878),(-1359848396685640,0),(0,1076360310941548)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨2170849833285632,[11, 5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨52588961039727104,[0, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨17297783164915200,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR11 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-1076360310941549,-538180155470775),(-6799241983428197,-5439393586742557),(-3523323794622883,-2261281151908758),(-2719696793371279,-1359848396685640),(0,1075082729799257)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done
def boxR12 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨49213435231899136,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨10992649693979392,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨11851509112049408,[11, 4, 12, 0, 2, 7, 1]⟩,.terminal⟩] .done
def boxR13 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(1076360310941548,2152720621883097)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨8811500253543936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨11798441399458048,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨51447652384925952,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR14 : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-831593634361634),(-2719696793371279,0),(0,1076360310941548)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR15 : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,-1061846470350429),(-5439393586742557,-2719696793371279),(0,1076360310941548)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((515,2177,12,0),boxR00),((515,2177,14,0),boxR01),((515,2177,15,0),boxR02),((515,2178,2,0),boxR03),((515,2178,9,0),boxR04),((515,2178,11,0),boxR05),((515,2178,13,0),boxR06),((515,2178,14,0),boxR07),((515,2178,15,0),boxR08),((515,2179,3,0),boxR09),((515,2179,9,0),boxR10),((515,2179,16,0),boxR11),((515,2284,5,0),boxR12),((515,2292,4,0),boxR13),((515,2326,2,0),boxR14),((515,2326,4,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 515 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 515 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (515,2177,12,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (515,2177,14,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (515,2177,15,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (515,2178,2,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (515,2178,9,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (515,2178,11,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (515,2178,13,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (515,2178,14,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (515,2178,15,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (515,2179,3,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (515,2179,9,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (515,2179,16,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (515,2284,5,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (515,2292,4,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (515,2326,2,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (515,2326,4,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0515B003
