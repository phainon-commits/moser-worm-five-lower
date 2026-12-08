import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B060
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-596881153877831)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR01 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-620921008400765)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR02 : Box := [(73100456770960552,73395216677295070),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-5439393586742557,-5099431487571148),(-8610882487532389,-8072702332061615),(-7649147231356722,-7479166181771017),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]
def boxR02L : Box := [(73100456770960552,73395216677295070),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-5439393586742557,-5099431487571148),(-8610882487532389,-8072702332061615),(-7649147231356722,-7479166181771017),(-10225422953944712,-9956332876209325),(-679924198342820,0),(-3229080932824647,-2152720621883098)]
def boxR02LL : Box := [(73100456770960552,73395216677295070),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-5439393586742557,-5269412537156853),(-8610882487532389,-8072702332061615),(-7649147231356722,-7479166181771017),(-10225422953944712,-9956332876209325),(-679924198342820,0),(-3229080932824647,-2152720621883098)]
def boxR02LLL : Box := [(73100456770960552,73395216677295070),(343984810692382908,344426950551884685),(5305678314021330,7074237752028440),(-5439393586742557,-5269412537156853),(-8610882487532389,-8072702332061615),(-7649147231356722,-7479166181771017),(-10225422953944712,-9956332876209325),(-679924198342820,0),(-3229080932824647,-2152720621883098)]
def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR02LLR : Box := [(73100456770960552,73395216677295070),(344426950551884685,344869090411386463),(5305678314021330,7074237752028440),(-5439393586742557,-5269412537156853),(-8610882487532389,-8072702332061615),(-7649147231356722,-7479166181771017),(-10225422953944712,-9956332876209325),(-679924198342820,0),(-3229080932824647,-2152720621883098)]
def boxR02LLRL : Box := [(73100456770960552,73395216677295070),(344426950551884685,344869090411386463),(5305678314021330,7074237752028440),(-5439393586742557,-5269412537156853),(-8610882487532389,-8072702332061615),(-7649147231356722,-7479166181771017),(-10225422953944712,-9956332876209325),(-679924198342820,0),(-3229080932824647,-2690900777353873)]
def ruleR02LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done
def boxR02LLRR : Box := [(73100456770960552,73395216677295070),(344426950551884685,344869090411386463),(5305678314021330,7074237752028440),(-5439393586742557,-5269412537156853),(-8610882487532389,-8072702332061615),(-7649147231356722,-7479166181771017),(-10225422953944712,-9956332876209325),(-679924198342820,0),(-2690900777353873,-2152720621883098)]
def ruleR02LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR02LR : Box := [(73100456770960552,73395216677295070),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-5269412537156853,-5099431487571148),(-8610882487532389,-8072702332061615),(-7649147231356722,-7479166181771017),(-10225422953944712,-9956332876209325),(-679924198342820,0),(-3229080932824647,-2152720621883098)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR02R : Box := [(73100456770960552,73395216677295070),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-5439393586742557,-5099431487571148),(-8610882487532389,-8072702332061615),(-7649147231356722,-7479166181771017),(-9956332876209325,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR03 : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-8159090380113836,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3246110304023629)]
def boxR03L : Box := [(73100456770960552,73689976583629588),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-8159090380113836,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3246110304023629)]
def boxR03LL : Box := [(73100456770960552,73689976583629588),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-8159090380113836,-7819128280942427),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3246110304023629)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨24787195090715136,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨47270398947212800,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR03LR : Box := [(73100456770960552,73689976583629588),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3246110304023629)]
def boxR03LRL : Box := [(73100456770960552,73395216677295070),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3246110304023629)]
def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03LRR : Box := [(73395216677295070,73689976583629588),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3246110304023629)]
def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨24787195090715136,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨47270398947212800,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR03R : Box := [(73689976583629588,74279496396298625),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-8159090380113836,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3246110304023629)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨24787195090715136,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨47270398947212800,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR04 : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2789296863164542)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨34830089250394624,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨37227504787533312,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] .done
def boxR05 : Box := [(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-4079545190056918,-3075557184695257),(-8457187962905131,-8072702332061615),(-6799241983428197,-6119317785085377),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩] .done
def boxR06 : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8072702332061615,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR07 : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8072702332061615,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR08 : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(0,3537118876014220),(-6799241983428197,-6542738025499428),(-7668686210930058,-7568802135802503),(-9975863006209394,-9518938776799475),(-9534138425541850,-9081342195550377),(-2719696793371279,-1359848396685640),(-2152720621883098,-1108628422127673)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨29376619443275008,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20805612190829056,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨15439331669962752,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3238933881526016,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2775751558828544,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨421345293506560,[2, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-581759147193032)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done
def boxR10 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨49976903198397952,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨15013162699548416,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨7067528139981568,[0, 9, 6, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done
def boxR11 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def boxR11L : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 4 .terminal)⟩] .done
def boxR11R : Box := [(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def ruleR11R : FullHigh.Rule := .corner [⟨⟨48070014690894848,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨23987579347033088,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR12 : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-9518938776799475,-8159090380113836),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3609431898922266,-2152720621883098)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,.terminal⟩] .done
def boxR13 : Box := [(70742377520284405,71921417145622478),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-9149062643003164,-8879972565267777),(-1359848396685640,-679924198342820),(-1076360310941549,-319136598810519)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,.terminal⟩] .done
def boxR14 : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7161548466970823,-7023866580890673),(-10702257597307236,-10198862975142295),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,-602921741986031)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done
def boxR15 : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7501438373440206,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-1359848396685640,-679924198342820),(-1076360310941549,-381874984211522)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02LLL,boxR02LLL),(ruleR02LLRL,boxR02LLRL),(ruleR02LLRR,boxR02LLRR),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03LL,boxR03LL),(ruleR03LRL,boxR03LRL),(ruleR03LRR,boxR03LRR),(ruleR03R,boxR03R),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11L,boxR11L),(ruleR11R,boxR11R),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,35654,11,0),boxR00),((768,35655,7,0),boxR01),((768,35684,0,0),boxR02),((768,35685,3,0),boxR03),((768,35710,4,0),boxR04),((768,35756,1,0),boxR05),((768,35827,19,0),boxR06),((768,35827,20,0),boxR07),((768,35832,0,0),boxR08),((768,35849,44,0),boxR09),((768,35853,3,0),boxR10),((768,35854,4,0),boxR11),((768,35868,8,0),boxR12),((768,35873,13,0),boxR13),((768,35874,3,0),boxR14),((768,35874,6,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,35654,11,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,35655,7,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit
theorem geometryR02LLRL : EfficientHigh.check ruleR02LLRL boxR02LLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRL boxR02LLRL).symm.trans geometryR02LLRL) hit
theorem geometryR02LLRR : EfficientHigh.check ruleR02LLRR boxR02LLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRR boxR02LLRR).symm.trans geometryR02LLRR) hit
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLR 8 hit with left | right
  · exact areaR02LLRL p w left
  · exact areaR02LLRR p w right
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (768,35684,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit
theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit
theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 0 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (768,35685,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (768,35710,4,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (768,35756,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,35827,19,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,35827,20,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,35832,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (768,35849,44,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,35853,3,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit
theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (768,35854,4,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (768,35868,8,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (768,35873,13,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,35874,3,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,35874,6,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B060
