import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-8812178979357042,-8610882487532389),(-14231789153656486,-13598483966856393),(-10763603109415486,-10194505922646797),(-1359848396685640,-23505187175172),(-2152720621883098,-1444592630873869)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9131711174358829),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR02 : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-11558711371827934,-11238535432295408),(-8722348379749660,-8610882487532389),(-11323686611745969,-10904020301765314),(-9684599725924626,-9504973834930938),(-4637095687812983,-4079545190056918),(-2152720621883098,-1849972802260564)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done
def boxR03 : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12194499032814626,-10878787173485114),(-10370165763664638,-9095558438278120),(-2719696793371279,-1483680993335684),(-2152720621883098,-1563195827780597)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done
def boxR04 : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-3411197134268283)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR05 : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(0,3537118876014220),(-15978218661056262,-15638256561884852),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9076869580688443),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(0,3537118876014220),(-16318180760227671,-15978218661056262),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9009550494034449),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8864359486079607),(-5439393586742557,-2719696793371279),(-4305441243766195,-2330607042556708)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR08 : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8986274450008318),(-5439393586742557,-2719696793371279),(-2152720621883098,-511167204617835)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR09 : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9293866701678021),(-1359848396685640,0),(-2152720621883098,-698738165930144)]
def boxR09L : Box := [(70742377520284405,73100456770960552),(345753370130390018,346195509989891795),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9293866701678021),(-1359848396685640,0),(-2152720621883098,-698738165930144)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR09R : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9293866701678021),(-1359848396685640,0),(-2152720621883098,-698738165930144)]
def boxR09RL : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-9687242798473938,-9418152720738551),(-16318180760227671,-13598483966856393),(-10763603109415486,-9293866701678021),(-1359848396685640,0),(-2152720621883098,-698738165930144)]
def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR09RR : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-9418152720738551,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9293866701678021),(-1359848396685640,0),(-2152720621883098,-698738165930144)]
def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done
def boxR10 : Box := [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9635958688221204,-9149062643003164),(-14958332363542032,-13598483966856393),(-10367841906256915,-9006983802534818),(-5439393586742557,-2719696793371279),(-2152720621883098,-1514414277768800)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR11 : Box := [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9368773452984208),(-5439393586742557,-2719696793371279),(-2152720621883098,-813803334969610)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR12 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9646997911627814,-9149062643003164),(-16264528837434850,-14958332363542032),(-10763603109415486,-10136444795674796),(-4079545190056918,-2719696793371279),(-2152720621883098,-1556443310643303)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,1) .done .done)
def boxR13 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨14639485857087232,[9, 6, 2, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨57418108180840704,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩] (.branch (2,3) .done (.branch (1,3) .done (.branch (0,1) .done .done)))
def boxR14 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def boxR14L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346195509989891795),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def ruleR14L : FullHigh.Rule := .corner [⟨⟨68667914733881856,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨3389679304046080,[2, 1, 5, 4, 0, 6]⟩,.terminal⟩] .done
def boxR14R : Box := [(73100456770960552,74279496396298625),(346195509989891795,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def boxR14RL : Box := [(73100456770960552,74279496396298625),(346195509989891795,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9687242798473938,-9418152720738551),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def ruleR14RL : FullHigh.Rule := .corner [⟨⟨68667914733881856,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨3389679304046080,[2, 1, 5, 4, 0, 6]⟩,.terminal⟩] .done
def boxR14RR : Box := [(73100456770960552,74279496396298625),(346195509989891795,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9418152720738551,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def boxR14RRL : Box := [(73100456770960552,73689976583629588),(346195509989891795,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9418152720738551,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def boxR14RRLL : Box := [(73100456770960552,73689976583629588),(346195509989891795,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9418152720738551,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]
def ruleR14RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR14RRLR : Box := [(73100456770960552,73689976583629588),(346195509989891795,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9418152720738551,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def ruleR14RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR14RRR : Box := [(73689976583629588,74279496396298625),(346195509989891795,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9418152720738551,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def boxR14RRRL : Box := [(73689976583629588,74279496396298625),(346195509989891795,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9418152720738551,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]
def ruleR14RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR14RRRR : Box := [(73689976583629588,74279496396298625),(346195509989891795,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9418152720738551,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def ruleR14RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 12, 0]⟩,.terminal⟩] .done
def boxR15 : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-9491719561083603,-9149062643003164),(-14672154728100475,-13598483966856393),(-10763603109415486,-10246721737590441),(-1359848396685640,0),(-2152720621883098,-1656593998868797)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09L,boxR09L),(ruleR09RL,boxR09RL),(ruleR09RR,boxR09RR),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14L,boxR14L),(ruleR14RL,boxR14RL),(ruleR14RRLL,boxR14RRLL),(ruleR14RRLR,boxR14RRLR),(ruleR14RRRL,boxR14RRRL),(ruleR14RRRR,boxR14RRRR),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,27503,3,0),boxR00),((768,27503,9,0),boxR01),((768,27509,1,0),boxR02),((768,27510,3,0),boxR03),((768,27523,1,0),boxR04),((768,27533,0,0),boxR05),((768,27533,1,0),boxR06),((768,27533,31,0),boxR07),((768,27533,33,0),boxR08),((768,27533,38,0),boxR09),((768,27534,3,0),boxR10),((768,27534,29,0),boxR11),((768,27538,3,0),boxR12),((768,27538,10,0),boxR13),((768,27538,11,0),boxR14),((768,27547,31,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,27503,3,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,27503,9,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,27509,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (768,27510,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (768,27523,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (768,27533,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,27533,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,27533,31,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,27533,33,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit
theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit
theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (768,27533,38,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,27534,3,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (768,27534,29,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (768,27538,3,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (768,27538,10,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit
theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit
theorem geometryR14RRLL : EfficientHigh.check ruleR14RRLL boxR14RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR14RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLL boxR14RRLL).symm.trans geometryR14RRLL) hit
theorem geometryR14RRLR : EfficientHigh.check ruleR14RRLR boxR14RRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR14RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLR boxR14RRLR).symm.trans geometryR14RRLR) hit
theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRL 8 hit with left | right
  · exact areaR14RRLL p w left
  · exact areaR14RRLR p w right
theorem geometryR14RRRL : EfficientHigh.check ruleR14RRRL boxR14RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR14RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRL boxR14RRRL).symm.trans geometryR14RRRL) hit
theorem geometryR14RRRR : EfficientHigh.check ruleR14RRRR boxR14RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR14RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRR boxR14RRRR).symm.trans geometryR14RRRR) hit
theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRR 8 hit with left | right
  · exact areaR14RRRL p w left
  · exact areaR14RRRR p w right
theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 0 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right
theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right
theorem source_R14 : stationaryView.lookup (768,27538,11,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,27547,31,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B025
