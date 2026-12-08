import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0880B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10235913098484753,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR00L : Box := [(67205258644270184,67794778456939221),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10235913098484753,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨31685519310209024,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨9749982289697536,[0, 2, 7, 3, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26403693900452352,[2, 7, 3, 1, 4, 5, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4218398537569024,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10235913098484753,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR00RL : Box := [(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10235913098484753,-9423397793008571),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨31685519310209024,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨9749982289697536,[0, 2, 7, 3, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26403693900452352,[2, 7, 3, 1, 4, 5, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4218398537569024,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR00RR : Box := [(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-9423397793008571,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 4, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨29366649468804352,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨42690944569123584,[0, 2, 7, 3, 8, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done
def boxR03 : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-9274720278366203),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨29639099179587584,[7, 1, 11, 5, 0, 9, 2]⟩,.terminal⟩,⟨⟨31401808339806208,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨11016686518534144,[2, 7, 1, 11, 5, 0]⟩,.terminal⟩] .done
def boxR04 : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8659413277116932),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done
def boxR05 : Box := [(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9460036557561065),(4079545190056917,5439393586742556),(-2152720621883098,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12349486991254865,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 3, 4, 5, 0]⟩,.terminal⟩] .done
def boxR07 : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,19037877553598947),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3, 1]⟩,.terminal⟩] .done
def boxR08 : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3, 1]⟩,.terminal⟩] .done
def boxR09 : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,19037877553598947),(-10458710855794384,-9687242798473938),(12238635570170752,13598483966856391),(-10763603109415486,-9727285203480813),(4079545190056917,5439393586742556),(-2152720621883098,-1084479040061801)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,17848010206499012),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]
def boxR10L : Box := [(69563337894946331,70152857707615368),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,17848010206499012),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]
def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 4, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR10R : Box := [(70152857707615368,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,17848010206499012),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]
def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR11 : Box := [(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-434497924561480)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR12 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-10542550587033454,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done
def boxR13 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-252818392137712)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(17678029156913308,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14278408165199210),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2870720503275520)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR15 : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10L,boxR10L),(ruleR10R,boxR10R),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((880,11766,14,0),boxR00),((880,11766,15,0),boxR01),((880,11777,17,0),boxR02),((880,11777,19,0),boxR03),((880,11777,20,0),boxR04),((880,11781,6,0),boxR05),((880,11786,4,0),boxR06),((880,11791,5,0),boxR07),((880,11791,14,0),boxR08),((880,11791,20,0),boxR09),((880,11799,0,0),boxR10),((880,11802,17,0),boxR11),((880,11803,6,0),boxR12),((880,11815,2,0),boxR13),((880,11829,1,0),boxR14),((880,11838,7,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 880 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 880 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (880,11766,14,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (880,11766,15,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (880,11777,17,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (880,11777,19,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (880,11777,20,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (880,11781,6,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (880,11786,4,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (880,11791,5,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (880,11791,14,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (880,11791,20,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit
theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : stationaryView.lookup (880,11799,0,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (880,11802,17,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (880,11803,6,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (880,11815,2,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (880,11829,1,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (880,11838,7,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0880B006
