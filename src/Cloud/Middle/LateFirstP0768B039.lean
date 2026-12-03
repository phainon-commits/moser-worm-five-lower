import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B039
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-506351595608281)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨32787544738288640,[7, 1, 11, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨39270049299639296,[7, 1, 3, 5, 4, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,29319,9,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨8067293348676864,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨41804125239904256,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨17458493356686592,[7, 1, 3, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨4727682092660224,[0, 6, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (768,29322,14,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-377721584491175)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨9548033524203520,[7, 1, 11, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨45306996467067648,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨17202564046656768,[7, 1, 3, 5, 4, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,29337,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3388687062466775)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨18907457784333568,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨42079276910951168,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨11070859342643200,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (768,29345,8,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨18181587947490560,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨53049367657978880,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨826638432458496,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (768,29351,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨21384967422321920,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨50672626615606016,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (768,29351,10,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨52161460767581440,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨12162423835294208,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨7733709435052288,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,29351,12,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1005988144028167)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (768,29355,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2499898433413476)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,29355,14,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1005922571617593)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,29356,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨17901240332598016,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨42937440134985728,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨11218913570344192,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,29366,11,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨52149591221826304,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨12275821885586176,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨7632180930515456,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,29366,13,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨13133082720502784,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨47999719159539200,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨10924792157885952,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (768,29373,7,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨19649184634782720,[2, 7, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨52408409403145216,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,29373,8,0) = some boxR13 := by native_decide

def boxR14 : Box := [(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨29497904637853184,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨16000982126440448,[0, 9, 6, 2, 1, 11, 5, 4]⟩,.terminal⟩,⟨⟨26558707273634304,[0, 9, 6, 2, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,29388,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-341180457978602)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨9349417555048448,[2, 7, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨17030054467854336,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨45678122015025152,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (768,29395,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B039
