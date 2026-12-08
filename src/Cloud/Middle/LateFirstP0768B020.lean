import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-9602230690179871,-9149062643003164),(-17678029156913310,-16998104958570491),(-10763603109415486,-10207316321714860),(-4079545190056918,-2719696793371279),(-2152720621883098,-1583819431770192)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) .done .done) .done)
def boxR01 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-1054320054653167)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨29960559003426560,[6, 2, 7, 10, 1, 12, 4]⟩,.terminal⟩,⟨⟨6160070796120064,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨10622740656519936,[6, 2, 10, 1, 12, 4]⟩,.terminal⟩,⟨⟨25314223581861376,[4, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done
def boxR03 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8430879735321883,-7534522176590841),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-946918210739635)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8029571538574272,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4225020645364225,-2152720621883098)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩] .done
def boxR05 : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def boxR05L : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-18357953355256130,-17678029156913310),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨13937046496791808,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11546106620780544,[2, 1, 5, 4, 0, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12830254269671936,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32053765864249856,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1690420786433792,[4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def boxR06 : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8352318943422032,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,(.rotate 2 .terminal)⟩] .done
def boxR07 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8608871360082790,-7484670571307580),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-2719696793371279,-655649165847344),(-2152720621883098,-1436995598734451)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR08 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-994136110960809)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done
def boxR09 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-6431294471136310,-4305441243766195)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨24799664770770688,[10, 1, 3, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨28266364515613184,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18991564751544064,[10, 1, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR10 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-8604996823251371,-4305441243766195)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done
def boxR11 : Box := [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1400662718668647)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨18808763634298624,[11, 4, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨39505094286268160,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨7869089859973120,[6, 2, 7, 1, 3, 5, 4]⟩,.terminal⟩,⟨⟨5874646257388032,[2, 1, 11, 4, 9, 6]⟩,.terminal⟩] .done
def boxR12 : Box := [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1451746508809955)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨21787653279424768,[11, 4, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨43184870587535616,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨7085070170967552,[6, 2, 7, 1, 3, 5, 4]⟩,.terminal⟩] .done
def boxR13 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(-8578481790373235,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-5667700867692328,-4305441243766195)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 5, 4]⟩,.terminal⟩] .done
def boxR14 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-8578481790373235,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 5, 4]⟩,.terminal⟩] .done
def boxR15 : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(0,3537118876014220),(-19717801751941769,-19037877553598949),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2033300291859980,-249954823350645)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,26817,1,0),boxR00),((768,26893,1,0),boxR01),((768,26909,7,0),boxR02),((768,26909,10,0),boxR03),((768,26940,2,0),boxR04),((768,26944,9,0),boxR05),((768,26944,17,0),boxR06),((768,26959,6,0),boxR07),((768,26963,2,0),boxR08),((768,26973,2,0),boxR09),((768,26978,1,0),boxR10),((768,27004,12,0),boxR11),((768,27005,7,0),boxR12),((768,27034,1,0),boxR13),((768,27034,3,0),boxR14),((768,27052,7,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,26817,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,26893,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,26909,7,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (768,26909,10,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (768,26940,2,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (768,26944,9,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,26944,17,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,26959,6,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,26963,2,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (768,26973,2,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,26978,1,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (768,27004,12,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (768,27005,7,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (768,27034,1,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,27034,3,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,27052,7,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B020
