import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B046
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨36875917487135744,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨22293629676259584,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨9877424694288128,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨3010622180244480,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) .done .done))
def boxR01 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8155611079185714,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-1076360310941549,-290013801604150)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨53479836014292992,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨7483644513053952,[0, 9, 6, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨11094113510580992,[0, 9, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨5274915375366400,[0, 9, 6, 2, 1, 11, 5, 4]⟩,.terminal⟩,⟨⟨29327352888990208,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨37455325773571328,[0, 9, 6, 2, 1, 5, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨9674268447356672,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨42524904161804544,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨2386040792284416,[9, 6, 2, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨17472380636482304,[9, 6, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done
def boxR05 : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨36174734397179904,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨12051163613051648,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨14755879942739968,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨9075816084956416,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩] .done
def boxR06 : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨22563696184574208,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨49493897853353728,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩] .done
def boxR07 : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨22563696184574208,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨49493897853353728,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩] .done
def boxR08 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8066457820962288,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1145691245621081)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨30870095516872192,[2, 1, 11, 5, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨31446983469442304,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨9740515051613440,[2, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩] .done
def boxR09 : Box := [(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8995061153025303),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨21085842189899520,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨45035920360035840,[9, 6, 2, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨5935831487992576,[9, 6, 2, 1, 11, 4, 0]⟩,.terminal⟩] .done
def boxR10 : Box := [(71921417145622478,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8962884554983606),(-4079545190056918,-2719696793371279),(-4305441243766195,-3447916243038130)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR11 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2255062581543285)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done
def boxR12 : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8597680815728700,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨27651133918086912,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨20996282056553728,[9, 6, 2, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨23410178063287296,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR13 : Box := [(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-95436680423533)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨20966262970552064,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩,⟨⟨40420270833268480,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨7261161901486592,[0, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨3409898332620800,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done
def boxR14 : Box := [(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨20177439216164864,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩,⟨⟨39821963020844032,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨8775177827508736,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨3283013973410304,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done
def boxR15 : Box := [(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8663793658258498),(-4079545190056918,-2719696793371279),(-1076360310941549,-372295647660119)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,30301,17,0),boxR00),((768,30302,5,0),boxR01),((768,30314,3,0),boxR02),((768,30315,18,0),boxR03),((768,30316,11,0),boxR04),((768,30316,15,0),boxR05),((768,30337,14,0),boxR06),((768,30337,19,0),boxR07),((768,30339,5,0),boxR08),((768,30351,10,0),boxR09),((768,30361,15,0),boxR10),((768,30362,2,0),boxR11),((768,30368,1,0),boxR12),((768,30383,18,0),boxR13),((768,30383,19,0),boxR14),((768,30383,20,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,30301,17,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,30302,5,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,30314,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (768,30315,18,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (768,30316,11,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (768,30316,15,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,30337,14,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,30337,19,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,30339,5,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (768,30351,10,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,30361,15,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (768,30362,2,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (768,30368,1,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (768,30383,18,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,30383,19,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,30383,20,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B046
