import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19589964464431073,-19037877553598949),(10324781008635788,10723048374915000),(-13598483966856393,-12805091305685994),(8746890475703036,9178612741742177),(-7873060282596072,-5439393586742557),(0,3928400603538677)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-20787392341995446,-19037877553598949),(12027315326583467,12916323731298582),(-16318180760227671,-14409160362532725),(10775811106997391,11800624297467968),(-8159090380113836,-5439393586742557),(876507132725474,4305441243766194)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,11053496487544437),(-17678029156913310,-16318180760227671),(10763603109415485,11032693187150872),(-14958332363542032,-13598483966856393),(8990087737884805,10763603109415485),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-18596780954863445,-16318180760227671),(11720997773752295,12916323731298582),(-13598483966856393,-10980567083911805),(10763603109415485,12160379041461727),(-8159090380113836,-5439393586742557),(526553662672754,4305441243766194)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨14614773902406400,[9, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨57442820135521536,[9, 2, 1, 6, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(16506554754733027,17096074567402063),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (2,1) (.branch (1,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done) .done))
def boxR05 : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,4305441243766194)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨50623773547111680,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨9820792163390208,[9, 1, 4, 12]⟩,.terminal⟩,⟨⟨11613028327426048,[2, 1, 6, 4, 7, 12]⟩,.terminal⟩] .done
def boxR06 : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def boxR06L : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def boxR06LL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06LR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def boxR06LRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06LRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12378143575827807,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def boxR06LRRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12378143575827807,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def ruleR06LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR06LRRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12378143575827807,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def ruleR06LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)
def boxR06R : Box := [(17685594380071100,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR07 : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,11495636347046215),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(9023919498861552,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR08 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12453218941904045),(-16318180760227671,-10878787173485114),(10739236113415619,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-13598483966856393,-12238635570170754),(10763603109415485,11940205621726958),(-16318180760227671,-13598483966856393),(9580125582056855,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4286654387848626)]
def boxR09L : Box := [(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-13598483966856393,-12238635570170754),(10763603109415485,11940205621726958),(-16318180760227671,-13598483966856393),(9580125582056855,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4286654387848626)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) .done .done) .done)
def boxR09R : Box := [(12379916066049769,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-13598483966856393,-12238635570170754),(10763603109415485,11940205621726958),(-16318180760227671,-13598483966856393),(9580125582056855,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4286654387848626)]
def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-9518938776799475),(11839963420357033,12916323731298582),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨19300038101909504,[9, 1, 4, 7, 12]⟩,.terminal⟩,⟨⟨31185367061774080,[12, 9, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨21572188874244352,[4, 12, 9, 8, 5, 10, 1]⟩,.terminal⟩] .done
def boxR11 : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(11839963420357033,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12743100878111106),(-6119317785085377,-5439393586742557),(3229080932824645,4305441243766194)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done
def boxR12 : Box := [(9432317002704587,10611356628042660),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-6119317785085377,-5439393586742557),(10763603109415485,11301783264886259),(-6799241983428197,-5439393586742557),(9139907005104703,10763603109415485),(-5779355685913967,-5439393586742557),(2152720621883097,3229080932824645)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR13 : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(12916323731298582,14035125965128471),(-13991652898069449,-10878787173485114),(12916323731298582,14798904756589131),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨26300694712912128,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨10869733939920896,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨634160680942080,[9, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨34253004704152832,[9, 1, 6, 4, 7]⟩,.terminal⟩] .done
def boxR14 : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(12916323731298582,14035125965128471),(-10878787173485114,-8059970475771052),(12916323731298582,14718252853310299),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR15 : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,11041230210604517),(-10878787173485114,-5439393586742557),(4331413682961224,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06LL,boxR06LL),(ruleR06LRL,boxR06LRL),(ruleR06LRRL,boxR06LRRL),(ruleR06LRRR,boxR06LRRR),(ruleR06R,boxR06R),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09L,boxR09L),(ruleR09R,boxR09R),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((270,18042,4,0),boxR00),((270,18055,7,0),boxR01),((270,18394,0,0),boxR02),((270,18429,9,0),boxR03),((270,18806,0,0),boxR04),((270,18807,2,0),boxR05),((270,18827,7,0),boxR06),((270,18927,0,0),boxR07),((270,18927,3,0),boxR08),((270,19258,0,0),boxR09),((270,19869,1,0),boxR10),((270,19885,1,0),boxR11),((270,20104,0,0),boxR12),((270,20194,2,0),boxR13),((270,20194,5,0),boxR14),((270,20211,7,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (270,18042,4,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (270,18055,7,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (270,18394,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (270,18429,9,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (270,18806,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (270,18807,2,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit
theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit
theorem geometryR06LRRL : EfficientHigh.check ruleR06LRRL boxR06LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR06LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRL boxR06LRRL).symm.trans geometryR06LRRL) hit
theorem geometryR06LRRR : EfficientHigh.check ruleR06LRRR boxR06LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR06LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRR boxR06LRRR).symm.trans geometryR06LRRR) hit
theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRR 8 hit with left | right
  · exact areaR06LRRL p w left
  · exact areaR06LRRR p w right
theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : stationaryView.lookup (270,18827,7,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (270,18927,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (270,18927,3,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit
theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (270,19258,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (270,19869,1,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (270,19885,1,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (270,20104,0,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (270,20194,2,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (270,20194,5,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (270,20211,7,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0270B019
