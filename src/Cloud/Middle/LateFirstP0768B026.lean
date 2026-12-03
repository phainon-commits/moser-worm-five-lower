import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13943145166914995),(-9264979532804157,-9149062643003164),(-15381302334065339,-14958332363542032),(-10763603109415486,-10560474192974447),(-3822713730363248,-2719696793371279),(-2152720621883098,-1971469111567914)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,27548,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-10131338794561269),(-5439393586742557,-4079545190056918),(-2152720621883098,-1486314698397770)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (768,27548,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9291310098241556,-9149062643003164),(-15437440243852467,-14958332363542032),(-10763603109415486,-10554966110486188),(-2719696793371279,-1577292454902237),(-2823491073839302,-2152720621883098)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 5, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,27548,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-14045631962339200),(-9229601415859355,-9149062643003164),(-15277558854201113,-14958332363542032),(-10763603109415486,-10582226939462617),(-2719696793371279,-1541168541859143),(-2152720621883098,-2014074605194719)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 5, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (768,27548,8,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9629187436109459),(-1359848396685640,0),(-2152720621883098,-1081830202904967)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (768,27548,10,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9451875314460330,-9149062643003164),(-13059972706741014,-12238635570170754),(-9999571395799753,-9333036489221098),(-4079545190056918,-2822905245599772),(-2152720621883098,-1786467724058997)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (768,27548,17,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-14278408165199213,-13938446066027803),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9821178410240054),(-1359848396685640,0),(-4305441243766195,-3326664208974569)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,27561,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(74279496396298625,75458536021636699),(346195509989891795,346637649849393573),(7074237752028440,10611356628042660),(-14108427115613508,-13938446066027803),(-9418152720738551,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-10042800908190926),(-2719696793371279,-1359848396685640),(-2152720621883098,-1430918981829232)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (768,27563,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(74279496396298625,75458536021636699),(346195509989891795,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-14108427115613508),(-9418152720738551,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9957107135057261),(-2719696793371279,-1359848396685640),(-2152720621883098,-1347679490348498)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,27563,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13938446066027803),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9959889278763065),(-1359848396685640,0),(-2152720621883098,-1295486013259006)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,27563,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9986410796824665),(-1359848396685640,0),(-4305441243766195,-3485902844887105)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,27564,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9858990632711457),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,27564,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9803594195566979),(-4079545190056918,-2719696793371279),(-4305441243766195,-3340242741995076)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (768,27564,7,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9900994445428046),(-4079545190056918,-2719696793371279),(-2152720621883098,-1295606349441049)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,27564,8,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9062709542884050),(-2719696793371279,-1359848396685640),(-4305441243766195,-2565879410546185)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨12326187267839232,[2, 1, 11, 5, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨2810852310795008,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨56920554459293696,[6, 2, 7, 1, 11, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,27564,11,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9040986340009436),(-1359848396685640,0),(-4305441243766195,-2507665521474824)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (768,27564,12,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B026
