import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B053
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-9847645885106126,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-10765667559484672),(-11886346893639249,-11839963420357035),(-11332382522194466,-10878787173485114),(-12331705338774126,-11738093437937794),(-625748146625367,0),(-4305441243766195,-4081615224589642)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11]⟩,(.rotate 6 .terminal)⟩] .done
def boxR02 : Box := [(70742377520284405,71921417145622478),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩] .done
def boxR03 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9920692109334255,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,-823882030647695)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR04 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9920692109334255,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-2152720621883098,-796598143241174)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR05 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨2919402516164096,[2, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨28399838127476992,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨40738353394286848,[6, 2, 1, 11, 4, 0]⟩,.terminal⟩] .done
def boxR06 : Box := [(70742377520284405,71921417145622478),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩] .done
def boxR07 : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-10526661887548091,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨9329847826855936,[9, 6, 2, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨15616983564440576,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨28762894174826496,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨18347868471804928,[9, 6, 2, 1, 8, 0]⟩,.terminal⟩] .done
def boxR08 : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-9687897081427802,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1106828423428605)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR09 : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-9763259957304249,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done
def boxR10 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-10222568752644869,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR11 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-10260271447573334,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4, 0]⟩,(.rotate 3 .terminal)⟩] .done
def boxR12 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8675549854725786),(-9005883483073860,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-3508735734709903)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done
def boxR13 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-10387226840204998,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2240434169377645)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR14 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-10372916922605006,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-97198488597760)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR15 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-10335501016900812,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-132674603870454)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,34200,4,0),boxR00),((768,34206,4,0),boxR01),((768,34231,3,0),boxR02),((768,34238,5,0),boxR03),((768,34238,6,0),boxR04),((768,34238,13,0),boxR05),((768,34255,2,0),boxR06),((768,34317,1,0),boxR07),((768,34322,1,0),boxR08),((768,34322,2,0),boxR09),((768,34328,5,0),boxR10),((768,34328,14,0),boxR11),((768,34328,16,0),boxR12),((768,34328,17,0),boxR13),((768,34328,18,0),boxR14),((768,34328,29,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,34200,4,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,34206,4,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,34231,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (768,34238,5,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (768,34238,6,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (768,34238,13,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,34255,2,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,34317,1,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,34322,1,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (768,34322,2,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,34328,5,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (768,34328,14,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (768,34328,16,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (768,34328,17,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,34328,18,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,34328,29,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B053
