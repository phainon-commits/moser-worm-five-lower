import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-5678609666853729)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨515631339059200,[6, 2, 1, 11, 5, 4]⟩,.terminal⟩,⟨⟨14633443542124800,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨56908519156743936,[4, 6, 2, 1, 11]⟩,.terminal⟩] .done
def boxR01 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-5939867444405163)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨55745157990034688,[2, 1, 11, 4, 0, 6]⟩,.terminal⟩,⟨⟨16312436047893248,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done
def boxR02 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-19037877553598949,-17932709697424946),(-11131115573983368,-10763603109415486),(-18981157058164024,-17678029156913310),(-10763603109415486,-10085127538928805),(-2719696793371279,0),(-8610882487532389,-7761090707796475)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)
def boxR03 : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8293803853607593,-4305441243766195)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨55395930119918336,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨14907597364704768,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨1754066553304832,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,1) .done .done) .done)))))))
def boxR04 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-16402756199501866),(-9687242798473938,-9149062643003164),(-17848010206499015,-17678029156913310),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-5644793037971730,-4305441243766195)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(70742377520284405,73100456770960552),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-5915173306928367,-4305441243766195)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9668595013712861),(-5439393586742557,-2719696793371279),(-2152720621883098,-1288675850046482)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done
def boxR07 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17040812503764851),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9660786852822911),(-2719696793371279,-1359848396685640),(-2152720621883098,-1251432161992038)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] .done
def boxR08 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done
def boxR09 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done
def boxR10 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done
def boxR11 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12399991438340109,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-3043611170954482)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR12 : Box := [(74279496396298625,75458536021636699),(347079789708895350,347521929568397128),(7074237752028440,8842797190035550),(-18357953355256130,-17937818580842235),(-10359967992812406,-10225422953944712),(-18017991256084720,-17678029156913310),(-11839963420357035,-11705418381489342),(-3859007699328272,-2719696793371279),(-3229080932824647,-2815776587821600)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR13 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(-19037877553598949,-18060506002179032),(-10359967992812406,-10225422953944712),(-18017991256084720,-17678029156913310),(-11301783264886261,-11032693187150874),(-4079545190056918,-2719696793371279),(-3229080932824647,-2522719073445287)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-19037877553598949,-18357953355256130),(-9626527069737579,-9149062643003164),(-18357953355256130,-18017991256084720),(-10763603109415486,-10287616583934787),(-2719696793371279,-1556086625552815),(-2777700634556019,-2152720621883098)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 11, 12, 5]⟩,(.rotate 1 .terminal)⟩] .done
def boxR15 : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9930256313790908),(-5439393586742557,-4079545190056918),(-2152720621883098,-1394171050021770)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,26167,20,0),boxR00),((768,26177,21,0),boxR01),((768,26181,15,0),boxR02),((768,26182,1,0),boxR03),((768,26237,0,0),boxR04),((768,26275,0,0),boxR05),((768,26275,7,0),boxR06),((768,26275,8,0),boxR07),((768,26280,1,0),boxR08),((768,26280,3,0),boxR09),((768,26280,8,0),boxR10),((768,26290,10,0),boxR11),((768,26359,0,0),boxR12),((768,26377,0,0),boxR13),((768,26466,1,0),boxR14),((768,26496,14,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,26167,20,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,26177,21,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,26181,15,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (768,26182,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (768,26237,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (768,26275,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,26275,7,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,26275,8,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,26280,1,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (768,26280,3,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,26280,8,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (768,26290,10,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (768,26359,0,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (768,26377,0,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,26466,1,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,26496,14,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B018
