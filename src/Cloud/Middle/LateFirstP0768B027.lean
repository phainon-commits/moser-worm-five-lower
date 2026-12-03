import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9870829695411888),(-2719696793371279,-1359848396685640),(-2152720621883098,-1245708627297606)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,27564,13,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9948309623401170),(-1359848396685640,0),(-2152720621883098,-1308101136247226)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (768,27564,14,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9005844571973078),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,27567,25,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8819389782792417),(-5439393586742557,-2719696793371279),(-4305441243766195,-2628097540118234)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (768,27567,26,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-16152754538715097,-13598483966856393),(-10763603109415486,-9676859299173071),(-5369235430883469,-2719696793371279),(-4305441243766195,-3429330427807928)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (768,27567,27,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9204362522971630),(-5439393586742557,-2719696793371279),(-2152720621883098,-869810099935589)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (768,27567,28,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9106766997030720),(-2719696793371279,0),(-4305441243766195,-2816515898736429)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,27567,32,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-16115146239234822,-13598483966856393),(-10763603109415486,-9408797843592575),(-2719696793371279,0),(-2152720621883098,-1018613355079553)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (768,27567,33,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9514195765815912),(-1359848396685640,0),(-2152720621883098,-969012510223545)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,27568,10,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9537682938592576,-9149062643003164),(-13342758411087219,-12238635570170754),(-10170146132406336,-9195588790321571),(-4079545190056918,-2719696793371279),(-2152720621883098,-1661862129568910)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,27568,18,0) = some boxR09 := by native_decide

def boxR10 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨19537035692347648,[9, 6, 2, 7, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨2667993690013440,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨48191274736626688,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨1661289918940160,[9, 6, 2, 10, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,27569,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-13213590129742650),(-9282153739767156,-9149062643003164),(-14076762284115467,-13598483966856393),(-10225422953944712,-10090877915077019),(-2719696793371279,-1444202799290124),(-2911786846693677,-2152720621883098)]

def boxR11L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346195509989891795),(3537118876014220,7074237752028440),(-13598483966856393,-13213590129742650),(-9282153739767156,-9149062643003164),(-14076762284115467,-13598483966856393),(-10225422953944712,-10090877915077019),(-2719696793371279,-1444202799290124),(-2911786846693677,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(73100456770960552,74279496396298625),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-13213590129742650),(-9282153739767156,-9149062643003164),(-14076762284115467,-13598483966856393),(-10225422953944712,-10090877915077019),(-2719696793371279,-1444202799290124),(-2911786846693677,-2152720621883098)]

def boxR11RL : Box := [(73100456770960552,74279496396298625),(346195509989891795,346416579919642684),(3537118876014220,7074237752028440),(-13598483966856393,-13213590129742650),(-9282153739767156,-9149062643003164),(-14076762284115467,-13598483966856393),(-10225422953944712,-10090877915077019),(-2719696793371279,-1444202799290124),(-2911786846693677,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(73100456770960552,74279496396298625),(346416579919642684,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-13213590129742650),(-9282153739767156,-9149062643003164),(-14076762284115467,-13598483966856393),(-10225422953944712,-10090877915077019),(-2719696793371279,-1444202799290124),(-2911786846693677,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨19576100397468672,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨45658836698501120,[6, 2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨6822656941958144,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (768,27575,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨48952957016437504,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨5500023742592768,[9, 6, 2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨17604613278897664,[9, 6, 2, 10, 1, 8, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (768,27575,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10326626403619101,-8990335616008295),(-5439393586742557,-4079545190056918),(-2152720621883098,-1399713720155167)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,27579,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(71331897332953441,71921417145622478),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12326080522983524),(-9257179298249551,-9149062643003164),(-13953159731334388,-13598483966856393),(-10763603109415486,-10306510085091531),(-3441047713174436,-2719696793371279),(-3081060223151935,-2152720621883098)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,27584,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9510025792848937),(-5439393586742557,-4079545190056918),(-4305441243766195,-2268146799468692)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (768,27584,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B027
