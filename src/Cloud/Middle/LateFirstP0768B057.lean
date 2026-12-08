import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B057
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-8839014578456656,-8159090380113836),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨2744137687144192,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨13547417701373440,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨44567725197251328,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨11198313452158976,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩] .done
def boxR01 : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-7360224944676258,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-4305441243766195,-2726273850267090)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩] .done
def boxR03 : Box := [(71921417145622478,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7966576628138495,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8262984820637571,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨25125239093218560,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨37304165399602944,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨9628189545106432,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done
def boxR05 : Box := [(71921417145622478,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-7966576628138495,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR06 : Box := [(71921417145622478,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩] .done
def boxR07 : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done
def boxR08 : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7800187717169575,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR09 : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7827296504622584,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR10 : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-7572151372773387,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7617929562265681),(-2719696793371279,-360932885656279),(-3502427812927824,-2152720621883098)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done
def boxR11 : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-7177651898086420,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7790921831152237),(-5439393586742557,-2719696793371279),(-4305441243766195,-3002051233017167)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR12 : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]
def boxR12L : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]
def boxR12LL : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-8341792409797002),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done
def boxR12LR : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8341792409797002,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR12LR : FullHigh.Rule := .corner [⟨⟨50763520642806272,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3912452149577984,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨14342042729508096,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨3039578516035584,[6, 2, 1, 5, 4, 0]⟩,.terminal⟩] .done
def boxR12R : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR12R : FullHigh.Rule := .corner [⟨⟨50763520642806272,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3912452149577984,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨14342042729508096,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨3039578516035584,[6, 2, 1, 5, 4, 0]⟩,.terminal⟩] .done
def boxR13 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨41072367695571968,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨30985226342355968,[1, 11, 5, 0, 9, 6, 2]⟩,.terminal⟩] .done
def boxR14 : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨26791688260639744,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨34415639241180160,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10850266536108032,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done
def boxR15 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨21644321958132736,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨41145586434740736,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨9267685645054464,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12LL,boxR12LL),(ruleR12LR,boxR12LR),(ruleR12R,boxR12R),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,34881,26,0),boxR00),((768,34883,26,0),boxR01),((768,34883,37,0),boxR02),((768,34884,3,0),boxR03),((768,34884,4,0),boxR04),((768,34884,6,0),boxR05),((768,34884,10,0),boxR06),((768,34884,12,0),boxR07),((768,34885,2,0),boxR08),((768,34885,3,0),boxR09),((768,34889,7,0),boxR10),((768,34889,20,0),boxR11),((768,34889,31,0),boxR12),((768,35007,5,0),boxR13),((768,35078,1,0),boxR14),((768,35147,20,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,34881,26,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,34883,26,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,34883,37,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (768,34884,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (768,34884,4,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (768,34884,6,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,34884,10,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,34884,12,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,34885,2,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (768,34885,3,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,34889,7,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (768,34889,20,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (768,34889,31,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (768,35007,5,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,35078,1,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,35147,20,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B057
