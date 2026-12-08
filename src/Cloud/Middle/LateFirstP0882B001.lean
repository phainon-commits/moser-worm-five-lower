import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0882B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(71921417145622478,73100456770960552),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6442727129006368,-5623703221348709),(13598483966856391,14958332363542030),(-8610882487532389,-7747584232370006),(6799241983428195,7479166181771014),(0,538180155470774)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩] .done
def boxR01 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-2152720621883098),(10878787173485113,13598483966856391),(-4305441243766195,-2152720621883098),(5439393586742556,6799241983428195),(0,1076360310941548)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨6610731644465920,[0, 2, 7, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨47349312536576512,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨18097549856885504,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done
def boxR02 : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(14148475504056880,15917034942063990),(14958332363542030,16318180760227669),(-7572042565806389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-7549648506731281),(6799241983428195,8159090380113834),(0,538180155470774)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8024048323991265,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-6270898590263524),(5439393586742556,8159090380113834),(0,1591177232697406)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(18713481110711630,19037877553598947),(-7622645011219524,-7534522176590841),(13598483966856391,14453026864055196),(-8279489612551958,-7219428729381788),(5439393586742556,8159090380113834),(0,190852464144797)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11]⟩,.terminal⟩] .done
def boxR05 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-3693252174610945,0),(5439393586742556,10878787173485113),(-4305441243766195,-875604971648119),(5439393586742556,8159090380113834),(0,2152720621883097)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨39373848394752000,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨13651423162321664,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨13010813014059776,[0, 2, 1, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6021509466794496,[0, 2, 3, 11, 4]⟩,.terminal⟩] (.branch (2,3) (.branch (0,3) .done .done) .done)
def boxR06 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨40748934876716288,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨16352084954319104,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨14956574206892544,[1, 11, 8, 5, 0, 9, 6, 2]⟩,.terminal⟩] .done
def boxR07 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4092932590309240,0),(16318180760227669,21757574346970226),(-4305441243766195,-505582741079896),(5439393586742556,8159090380113834),(0,2152720621883097)]
def boxR07L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,15917034942063990),(19037877553598947,21757574346970226),(-4092932590309240,0),(16318180760227669,21757574346970226),(-4305441243766195,-505582741079896),(5439393586742556,8159090380113834),(0,2152720621883097)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨29729580529274880,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨22303869200957952,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨20024144307695104,[5, 0, 9, 2, 7, 1, 3]⟩,.terminal⟩] .done
def boxR07R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(15917034942063990,17685594380071100),(19037877553598947,21757574346970226),(-4092932590309240,0),(16318180760227669,21757574346970226),(-4305441243766195,-505582741079896),(5439393586742556,8159090380113834),(0,2152720621883097)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨39373848394752000,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨13651423162321664,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨13010813014059776,[0, 2, 1, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6021509466794496,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07L,boxR07L),(ruleR07R,boxR07R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((882,3724,0,0),boxR00),((882,3743,1,0),boxR01),((882,3891,1,0),boxR02),((882,3913,1,0),boxR03),((882,3913,3,0),boxR04),((882,3976,2,0),boxR05),((882,3976,3,0),boxR06),((882,3976,8,0),boxR07)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 882 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 882 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (882,3724,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (882,3743,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (882,3891,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (882,3913,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (882,3913,3,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (882,3976,2,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (882,3976,3,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : stationaryView.lookup (882,3976,8,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
end FifthStrict.CloudMiddle.LateFirstP0882B001
