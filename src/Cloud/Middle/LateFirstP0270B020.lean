import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9638366132438011),(-10878787173485114,-7500057029362498),(7083610973259400,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR01 : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,14317685408629398),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9150683218293076),(-18291769085636240,-16318180760227671),(7691755449661300,8610882487532388),(-5439393586742557,-4079545190056918),(238422726000815,1076360310941548)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(9432317002704587,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10225422953944710),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(807270233206161,1076360310941548)]
def boxR03L : Box := [(9432317002704587,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(9687242798473936,10225422953944710),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(807270233206161,1076360310941548)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨21300327476193280,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨50757266561734656,[9, 10, 1, 4, 0]⟩,.terminal⟩] .done
def boxR03R : Box := [(9432317002704587,14148475504056880),(120262041784483484,123799160660497704),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10225422953944710),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(807270233206161,1076360310941548)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨12262147870996224,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨20952666981487872,[9, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨38842779185443840,[10, 1, 11, 6, 4, 7, 9]⟩,.terminal⟩] .done
def boxR04 : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def boxR04L : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(0,2152720621883097)]
def boxR04LL : Box := [(11790396253380733,12969435878718806),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(0,2152720621883097)]
def boxR04LLL : Box := [(11790396253380733,12969435878718806),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(0,1076360310941548)]
def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR04LLR : Box := [(11790396253380733,12969435878718806),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨62384138480664576,[11, 4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨9673455557263360,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done
def boxR04LR : Box := [(12969435878718806,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(0,2152720621883097)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-4759469388399738,-4079545190056918),(0,2152720621883097)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10492888493222514),(-5439393586742557,-4079545190056918),(583137608966977,2152720621883097)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(9432317002704587,10611356628042660),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10838218027465820),(-19037877553598949,-16318180760227671),(5974255490007884,8610882487532388),(-4079545190056918,-3399620991714099),(0,2152720621883097)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done
def boxR07 : Box := [(11790396253380733,14148475504056880),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10055760466478649),(-16318180760227671,-13598483966856393),(6535285108548085,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨60071918321764352,[11, 4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨11985675716163584,[11, 4, 0, 2, 5, 1]⟩,.terminal⟩] .done
def boxR08 : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9507660142036673),(-16318180760227671,-13598483966856393),(7480223897179499,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11822433248879487),(-18739975246887496,-16318180760227671),(9720488010635215,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done
def boxR10 : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(8953602095719640,10763603109415485),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(2152720621883097,2421810699618484)]
def boxR10L : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(8953602095719640,10763603109415485),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-5099431487571148),(2152720621883097,2421810699618484)]
def boxR10LL : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(10611356628042660,11053496487544437),(-17678029156913310,-16318180760227671),(8953602095719640,10763603109415485),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-5099431487571148),(2152720621883097,2421810699618484)]
def ruleR10LL : FullHigh.Rule := .corner [⟨⟨50590401418020608,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨21467192619907328,[11, 4, 7, 0, 9, 2, 1]⟩,.terminal⟩] .done
def boxR10LR : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(11053496487544437,11495636347046215),(-17678029156913310,-16318180760227671),(8953602095719640,10763603109415485),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-5099431487571148),(2152720621883097,2421810699618484)]
def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR10R : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(10611356628042660,11495636347046215),(-17678029156913310,-16318180760227671),(8953602095719640,10763603109415485),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-5099431487571148,-4759469388399738),(2152720621883097,2421810699618484)]
def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR11 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-15415655071446980),(12916323731298582,13261950863405266),(-17571381936153340,-16318180760227671),(12916323731298582,14921165596969223),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done
def boxR12 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(5250662498166236,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨63004780336317952,[7, 0, 8, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9052813701609984,[0, 8, 1, 11, 4, 7]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) .done (.branch (2,0) (.branch (0,3) .done .done) .done)) .done) .done))
def boxR13 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(5282228768386432,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,11785495805599705),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done
def boxR15 : Box := [(10611356628042660,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,11053496487544437),(-14958332363542032,-13598483966856393),(10763603109415485,11032693187150872),(-13598483966856393,-12238635570170754),(9308150678544159,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04LLL,boxR04LLL),(ruleR04LLR,boxR04LLR),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10LL,boxR10LL),(ruleR10LR,boxR10LR),(ruleR10R,boxR10R),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((270,20211,8,0),boxR00),((270,20211,10,0),boxR01),((270,21172,1,0),boxR02),((270,21185,0,0),boxR03),((270,21328,2,0),boxR04),((270,21328,3,0),boxR05),((270,21433,0,0),boxR06),((270,21607,1,0),boxR07),((270,21607,3,0),boxR08),((270,21664,0,0),boxR09),((270,21809,0,0),boxR10),((270,21906,19,0),boxR11),((270,21915,3,0),boxR12),((270,21915,7,0),boxR13),((270,21971,3,0),boxR14),((270,22727,0,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (270,20211,8,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (270,20211,10,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (270,21172,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (270,21185,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (270,21328,2,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (270,21328,3,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (270,21433,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (270,21607,1,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (270,21607,3,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (270,21664,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit
theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right
theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : stationaryView.lookup (270,21809,0,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (270,21906,19,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (270,21915,3,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (270,21915,7,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (270,21971,3,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (270,22727,0,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0270B020
