import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0302B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(505586343959598,2152720621883097)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨3703684127027712,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨34555292737129472,[6, 4, 7, 0, 2, 8, 3, 1]⟩,.terminal⟩,⟨⟨33798617173770752,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(343704635497750,2152720621883097)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨3633662743569408,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨41197939745372416,[4, 0, 2, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨27225991548986112,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (2,3) (.branch (1,0) .done .done) .done)
def boxR02 : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨36540715188603392,[6, 4, 12, 9, 8, 1]⟩,.terminal⟩,⟨⟨22335697377314560,[6, 4, 7, 0, 2, 8, 3, 1]⟩,.terminal⟩,⟨⟨13181181472009984,[9, 1, 6, 4, 12]⟩,.terminal⟩] .done
def boxR03 : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8252537190078012),(1359848396685639,2719696793371278),(9687242798473936,10739513535152666),(-5439393586742557,-2719696793371279),(1494739672292684,2152720621883097)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done
def boxR04 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-6799241983428197,-5439393586742557),(8610882487532388,10152692341978469),(0,1359848396685639),(9758164764829827,11955419862132126),(-5439393586742557,-2719696793371279),(2949211399309154,4305441243766194)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨32822034918002688,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨39235559119925248,[6, 4, 0, 9, 5, 1]⟩,.terminal⟩] .done
def boxR05 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-6799241983428197,-5439393586742557),(8610882487532388,10351623903566798),(0,1359848396685639),(9383798181917057,11773304381264428),(-5439393586742557,-2719696793371279),(2835201153446404,4305441243766194)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨27551565951516928,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨21021104241336832,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨23484923845074176,[4, 0, 2, 8, 1, 6]⟩,.terminal⟩] (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)
def boxR06 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(14148475504056880,21222713256085320),(-2719696793371279,0),(9687242798473936,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2334962924116301,4305441243766194)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨12909425843834112,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨59148168194093824,[1, 6, 4, 7, 0, 9]⟩,.terminal⟩] .done
def boxR07 : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3399620991714099,-3059658892542689),(8610882487532388,9687242798473936),(1359848396685639,2039772595028458),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2309050292724322,4305441243766194)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨26660547020557824,[0, 9, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨15877893169066496,[6, 4, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨29519153848303616,[0, 8, 1, 6, 4]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)
def boxR08 : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3399620991714099,-3059658892542689),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3069396980980955,4305441243766194)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR09 : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3399620991714099,-3059658892542689),(9687242798473936,10289010898379422),(1359848396685639,2039772595028458),(11839963420357033,12900278666834158),(-2719696793371279,-1359848396685640),(3813737515873943,4305441243766194)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR10 : Box := [(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3059658892542689,-2719696793371279),(9687242798473936,10540601429114728),(1359848396685639,2039772595028458),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(3633865908484586,4305441243766194)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨6746127103278336,[4, 0, 9, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3260275251955712,[6, 4, 7, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨18680973672680192,[8, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38935291438161408,[4, 0, 2, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨1237543735837440,[4, 0, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3197382836014848,[4, 0, 9, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,3) (.branch (0,0) .done .done) .done) .done)
def boxR11 : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-3926417578550753,-2719696793371279),(8610882487532388,9157355030925048),(1359848396685639,2574031286159697),(9925829815789158,10763603109415485),(-5439393586742557,-2719696793371279),(1614367528186631,2152720621883097)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done
def boxR12 : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(9149062643003162,9687242798473936),(0,1359848396685639),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]
def boxR12L : Box := [(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(9149062643003162,9687242798473936),(0,1359848396685639),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]
def boxR12LL : Box := [(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(9149062643003162,9687242798473936),(0,1359848396685639),(10225422953944710,10494513031680097),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]
def ruleR12LL : FullHigh.Rule := .corner [⟨⟨67954214398220800,[6, 4, 7, 0, 2, 8, 5, 1]⟩,.terminal⟩,⟨⟨4103379639707136,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done
def boxR12LR : Box := [(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(9149062643003162,9687242798473936),(0,1359848396685639),(10494513031680097,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]
def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR12R : Box := [(3537118876014219,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(9149062643003162,9687242798473936),(0,1359848396685639),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]
def ruleR12R : FullHigh.Rule := .corner [⟨⟨67954214398220800,[6, 4, 7, 0, 2, 8, 5, 1]⟩,.terminal⟩,⟨⟨4103379639707136,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done
def boxR13 : Box := [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(10494513031680097,10763603109415485),(1359848396685639,2719696793371278),(11839963420357033,12109053498092420),(-1359848396685640,0),(2821025983547263,4305441243766194)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2784634016254348,4305441243766194)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨24222388524955648,[6, 4, 7, 0, 2, 1]⟩,.terminal⟩,⟨⟨5510368163246848,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩,⟨⟨41737680354377984,[1, 6, 4, 7, 0, 9]⟩,.terminal⟩,⟨⟨587156995347456,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done
def boxR15 : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-1359848396685640,0),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2321008971030856,4305441243766194)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨24014777238540032,[6, 4, 7, 0, 2, 1]⟩,.terminal⟩,⟨⟨3318135903317504,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩,⟨⟨44724680896070400,[1, 6, 4, 7, 0, 9]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12LL,boxR12LL),(ruleR12LR,boxR12LR),(ruleR12R,boxR12R),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((302,351,6,0),boxR00),((302,352,6,0),boxR01),((302,363,6,0),boxR02),((302,432,4,0),boxR03),((302,548,3,0),boxR04),((302,549,4,0),boxR05),((302,579,6,0),boxR06),((302,635,2,0),boxR07),((302,635,3,0),boxR08),((302,635,4,0),boxR09),((302,637,5,0),boxR10),((302,643,2,0),boxR11),((302,688,6,0),boxR12),((302,705,0,0),boxR13),((302,705,7,0),boxR14),((302,705,8,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 302 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 302 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (302,351,6,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (302,352,6,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (302,363,6,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (302,432,4,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (302,548,3,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (302,549,4,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (302,579,6,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (302,635,2,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (302,635,3,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (302,635,4,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (302,637,5,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (302,643,2,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit
theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right
theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (302,688,6,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (302,705,0,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (302,705,7,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (302,705,8,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0302B000
