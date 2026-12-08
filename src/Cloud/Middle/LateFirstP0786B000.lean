import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0786B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-32636361520455340,-21757574346970227),(-8610882487532389,-3230398866219599),(0,10878787173485113),(0,1076360310941548)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (1,1) (.branch (2,0) .done .done) .done))
def boxR01 : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,4305441243766194)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨6050430986540544,[2, 10, 11, 12, 4, 0]⟩,.terminal⟩,⟨⟨33718045072944896,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨32289117978442496,[2, 10, 11, 3, 4, 0]⟩,.terminal⟩] .done
def boxR03 : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(0,2152720621883097)]
def boxR03L : Box := [(66026219018932111,68384298269608258),(360786125353450453,367860363105478894),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(0,2152720621883097)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨41198852102548224,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨14495116571145472,[2, 10, 11, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16363625364234240,[2, 10, 11, 3, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(68384298269608258,70742377520284405),(360786125353450453,367860363105478894),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(0,2152720621883097)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨39657224675327744,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨15087212856915200,[2, 10, 11, 12, 4, 0]⟩,.terminal⟩,⟨⟨17313156505684992,[2, 10, 11, 3, 4, 0]⟩,.terminal⟩] (.branch (2,1) (.branch (2,0) .done .done) .done)
def boxR04 : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,3979258735515997),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(0,1359848396685639),(1076360310941548,1345450388676935)]
def boxR04L : Box := [(67205258644270184,67794778456939221),(339563412097365133,343100530973379353),(3537118876014220,3979258735515997),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(0,1359848396685639),(1076360310941548,1345450388676935)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨64177782112902912,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨7879811925025024,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩] .done
def boxR04R : Box := [(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,3979258735515997),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(0,1359848396685639),(1076360310941548,1345450388676935)]
def boxR04RL : Box := [(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,3979258735515997),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(0,679924198342819),(1076360310941548,1345450388676935)]
def boxR04RLL : Box := [(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,3979258735515997),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(0,339962099171409),(1076360310941548,1345450388676935)]
def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨49185731375762432,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨8830633907047680,[11, 4, 12, 0, 2, 7, 1]⟩,.terminal⟩,⟨⟨14041228755117824,[1, 11, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done
def boxR04RLR : Box := [(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,3979258735515997),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(339962099171409,679924198342819),(1076360310941548,1345450388676935)]
def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨64177782112902912,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨7879811925025024,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩] .done
def boxR04RR : Box := [(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,3979258735515997),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(1076360310941548,1345450388676935)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨64177782112902912,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨7879811925025024,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩] .done
def boxR05 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1032155138727100),(1359848396685639,2719696793371278),(0,2152720621883097)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨22829525314505728,[5, 0, 6, 2, 10, 1, 11, 8]⟩,.terminal⟩,⟨⟨31518071169498368,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨17709997553923840,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR06 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(0,1359848396685639),(0,1076360310941548)]
def boxR06L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(0,679924198342819),(0,1076360310941548)]
def boxR06LL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(0,679924198342819),(0,1076360310941548)]
def boxR06LLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(0,339962099171409),(0,1076360310941548)]
def boxR06LLLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(0,339962099171409),(0,1076360310941548)]
def ruleR06LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done
def boxR06LLLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(0,339962099171409),(0,1076360310941548)]
def boxR06LLLRL : Box := [(66026219018932111,66615738831601147),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(0,339962099171409),(0,1076360310941548)]
def boxR06LLLRLL : Box := [(66026219018932111,66615738831601147),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(0,339962099171409),(0,1076360310941548)]
def ruleR06LLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR06LLLRLR : Box := [(66026219018932111,66615738831601147),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(0,339962099171409),(0,1076360310941548)]
def ruleR06LLLRLR : FullHigh.Rule := .corner [⟨⟨48469780153423616,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨23587813884504320,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done
def boxR06LLLRR : Box := [(66615738831601147,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(0,339962099171409),(0,1076360310941548)]
def ruleR06LLLRR : FullHigh.Rule := .corner [⟨⟨48469780153423616,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨23587813884504320,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done
def boxR06LLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(339962099171409,679924198342819),(0,1076360310941548)]
def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨48469780153423616,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨23587813884504320,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done
def boxR06LR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(0,679924198342819),(0,1076360310941548)]
def ruleR06LR : FullHigh.Rule := .corner [⟨⟨48469780153423616,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨23587813884504320,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done
def boxR06R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(679924198342819,1359848396685639),(0,1076360310941548)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨48469780153423616,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨23587813884504320,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done
def boxR07 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-412273200832362),(0,1359848396685639),(0,2152720621883097)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04L,boxR04L),(ruleR04RLL,boxR04RLL),(ruleR04RLR,boxR04RLR),(ruleR04RR,boxR04RR),(ruleR05,boxR05),(ruleR06LLLL,boxR06LLLL),(ruleR06LLLRLL,boxR06LLLRLL),(ruleR06LLLRLR,boxR06LLLRLR),(ruleR06LLLRR,boxR06LLLRR),(ruleR06LLR,boxR06LLR),(ruleR06LR,boxR06LR),(ruleR06R,boxR06R),(ruleR07,boxR07)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((786,86,0,0),boxR00),((786,247,4,0),boxR01),((786,438,3,0),boxR02),((786,497,0,0),boxR03),((786,831,3,0),boxR05),((786,843,0,0),boxR06),((786,1532,8,0),boxR07)]
private def batchLook_tailAdaptiveView : List (Later.SourceId × Box) := [((786,751,0,0),boxR04)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart stationaryView 786 batchLook_stationaryView && CloudMiddle.checkLookupPart tailAdaptiveView 786 batchLook_tailAdaptiveView)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 786 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_tailAdaptiveView : CloudMiddle.checkLookupPart tailAdaptiveView 786 batchLook_tailAdaptiveView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (786,86,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (786,247,4,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (786,438,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (786,497,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit
theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : tailAdaptiveView.lookup (786,751,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_tailAdaptiveView 0 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (786,831,3,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR06LLLL : EfficientHigh.check ruleR06LLLL boxR06LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR06LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLL boxR06LLLL).symm.trans geometryR06LLLL) hit
theorem geometryR06LLLRLL : EfficientHigh.check ruleR06LLLRLL boxR06LLLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR06LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLRLL boxR06LLLRLL).symm.trans geometryR06LLLRLL) hit
theorem geometryR06LLLRLR : EfficientHigh.check ruleR06LLLRLR boxR06LLLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR06LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLRLR boxR06LLLRLR).symm.trans geometryR06LLLRLR) hit
theorem areaR06LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLLRL 2 hit with left | right
  · exact areaR06LLLRLL p w left
  · exact areaR06LLLRLR p w right
theorem geometryR06LLLRR : EfficientHigh.check ruleR06LLLRR boxR06LLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR06LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLRR boxR06LLLRR).symm.trans geometryR06LLLRR) hit
theorem areaR06LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLLR 0 hit with left | right
  · exact areaR06LLLRL p w left
  · exact areaR06LLLRR p w right
theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLL 5 hit with left | right
  · exact areaR06LLLL p w left
  · exact areaR06LLLR p w right
theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit
theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right
theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 0 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : stationaryView.lookup (786,843,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (786,1532,8,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
end FifthStrict.CloudMiddle.LateFirstP0786B000
