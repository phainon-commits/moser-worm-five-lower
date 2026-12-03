import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0880B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨20640112528670976,[7, 1, 11, 8, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨27511545532211200,[8, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨23905935977045760,[2, 7, 1, 11, 8, 4, 0]⟩,.terminal⟩] (.branch (2,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (880,10521,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR01LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR01LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨38559932859860992,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16993593907618816,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.rotate 1 .terminal)⟩,⟨⟨16504067270448128,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit

def boxR01LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨38559932859860992,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16993593907618816,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.rotate 1 .terminal)⟩,⟨⟨16504067270448128,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨38559932859860992,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16993593907618816,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.rotate 1 .terminal)⟩,⟨⟨16504067270448128,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (880,10610,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨12164316484479744,[0, 6, 2, 1, 3, 12]⟩,.terminal⟩,⟨⟨59893277553448192,[6, 2, 7, 1, 3, 8, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (880,10619,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨48812084436660736,[6, 2, 7, 1, 3, 8, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23245509601267200,[6, 2, 7, 1, 3, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (880,10622,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 8, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨48812084436660736,[6, 2, 7, 1, 3, 8, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23245509601267200,[6, 2, 7, 1, 3, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (880,10622,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(-11301783264886261,-10763603109415486),(10878787173485113,11558711371827932),(-12916323731298583,-10763603109415486),(666183265519749,2719696793371278),(-3583343447000834,-2152720621883098)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (880,11145,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(-11301783264886261,-10763603109415486),(10878787173485113,11558711371827932),(-12916323731298583,-10763603109415486),(776628822205443,2719696793371278),(-3537622183007829,-2152720621883098)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (880,11145,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-10225422953944712,-9687242798473938),(10878787173485113,11558711371827932),(-12109053498092422,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2399759274403027)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (880,11175,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(8159090380113834,8839014578456653),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (880,11217,10,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(73100456770960552,74279496396298625),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(73100456770960552,74279496396298625),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LLLL : Box := [(73100456770960552,74279496396298625),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LLLLL : Box := [(73100456770960552,73689976583629588),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09LLLLL : FullHigh.Rule := .corner [⟨⟨43931452268807168,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨28126141769120768,[0, 2, 7, 1, 8]⟩,.terminal⟩] .done

theorem geometryR09LLLLL : EfficientHigh.check ruleR09LLLLL boxR09LLLLL = true := by decide +kernel

theorem areaR09LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLLL boxR09LLLLL).symm.trans geometryR09LLLLL) hit

def boxR09LLLLR : Box := [(73689976583629588,74279496396298625),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LLLLRL : Box := [(73689976583629588,74279496396298625),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09LLLLRL : FullHigh.Rule := .corner [⟨⟨43931452268807168,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨28126141769120768,[0, 2, 7, 1, 8]⟩,.terminal⟩] .done

theorem geometryR09LLLLRL : EfficientHigh.check ruleR09LLLLRL boxR09LLLLRL = true := by decide +kernel

theorem areaR09LLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLLRL boxR09LLLLRL).symm.trans geometryR09LLLLRL) hit

def boxR09LLLLRR : Box := [(73689976583629588,74279496396298625),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LLLLRRL : Box := [(73689976583629588,74279496396298625),(350174768725407793,350616908584909570),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LLLLRRLL : Box := [(73689976583629588,74279496396298625),(350174768725407793,350616908584909570),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR09LLLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LLLLRRLL : EfficientHigh.check ruleR09LLLLRRLL boxR09LLLLRRLL = true := by decide +kernel

theorem areaR09LLLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLLRRLL boxR09LLLLRRLL).symm.trans geometryR09LLLLRRLL) hit

def boxR09LLLLRRLR : Box := [(73689976583629588,74279496396298625),(350174768725407793,350616908584909570),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR09LLLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LLLLRRLR : EfficientHigh.check ruleR09LLLLRRLR boxR09LLLLRRLR = true := by decide +kernel

theorem areaR09LLLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLLRRLR boxR09LLLLRRLR).symm.trans geometryR09LLLLRRLR) hit

theorem areaR09LLLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLLLRRL 8 hit with left | right
  · exact areaR09LLLLRRLL p w left
  · exact areaR09LLLLRRLR p w right

def boxR09LLLLRRR : Box := [(73689976583629588,74279496396298625),(350616908584909570,351059048444411348),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09LLLLRRR : FullHigh.Rule := .corner [⟨⟨43931452268807168,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨28126141769120768,[0, 2, 7, 1, 8]⟩,.terminal⟩] .done

theorem geometryR09LLLLRRR : EfficientHigh.check ruleR09LLLLRRR boxR09LLLLRRR = true := by decide +kernel

theorem areaR09LLLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLLRRR boxR09LLLLRRR).symm.trans geometryR09LLLLRRR) hit

theorem areaR09LLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLLLRR 1 hit with left | right
  · exact areaR09LLLLRRL p w left
  · exact areaR09LLLLRRR p w right

theorem areaR09LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLLLR 3 hit with left | right
  · exact areaR09LLLLRL p w left
  · exact areaR09LLLLRR p w right

theorem areaR09LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLLL 0 hit with left | right
  · exact areaR09LLLLL p w left
  · exact areaR09LLLLR p w right

def boxR09LLLR : Box := [(73100456770960552,74279496396298625),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09LLLR : EfficientHigh.check ruleR09LLLR boxR09LLLR = true := by decide +kernel

theorem areaR09LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLR boxR09LLLR).symm.trans geometryR09LLLR) hit

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLL 6 hit with left | right
  · exact areaR09LLLL p w left
  · exact areaR09LLLR p w right

def boxR09LLR : Box := [(73100456770960552,74279496396298625),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨43931452268807168,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨28126141769120768,[0, 2, 7, 1, 8]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(73100456770960552,74279496396298625),(351059048444411348,351943328163414903),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨43931452268807168,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨28126141769120768,[0, 2, 7, 1, 8]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,74279496396298625),(351943328163414903,353711887601422013),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨43931452268807168,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨28126141769120768,[0, 2, 7, 1, 8]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (880,11232,13,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨28875966177698816,[7, 1, 11, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨43181627860229120,[2, 7, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (880,11315,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(63668139768255964,64847179393594037),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨13352056716027648,[7, 1, 4, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5095924293629696,[7, 3, 1, 4, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17990689406913280,[7, 1, 8, 4, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18112370448423680,[2, 7, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17506553172933632,[2, 7, 3, 4, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(64847179393594037,65436699206263074),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨13352056716027648,[7, 1, 4, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5095924293629696,[7, 3, 1, 4, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17990689406913280,[7, 1, 8, 4, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18112370448423680,[2, 7, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17506553172933632,[2, 7, 3, 4, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11218749272656522),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RRLL : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11218749272656522),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR11RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 4, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLL : EfficientHigh.check ruleR11RRLL boxR11RRLL = true := by decide +kernel

theorem areaR11RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLL boxR11RRLL).symm.trans geometryR11RRLL) hit

def boxR11RRLR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11218749272656522),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR11RRLR : EfficientHigh.check ruleR11RRLR boxR11RRLR = true := by decide +kernel

theorem areaR11RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLR boxR11RRLR).symm.trans geometryR11RRLR) hit

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRL 7 hit with left | right
  · exact areaR11RRLL p w left
  · exact areaR11RRLR p w right

def boxR11RRR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(11218749272656522,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨13352056716027648,[7, 1, 4, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5095924293629696,[7, 3, 1, 4, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17990689406913280,[7, 1, 8, 4, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18112370448423680,[2, 7, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17506553172933632,[2, 7, 3, 4, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (880,11366,9,0) = some boxR11 := by native_decide

def boxR12 : Box := [(67794778456939221,68384298269608258),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(14862796784070680,16318180760227669),(-12378143575827809,-11839963420357035),(11558711371827932,11898673470999342),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-3003996788056191)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 1, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (880,11463,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(67205258644270184,68384298269608258),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(14489233643331432,16318180760227669),(-12378143575827809,-11839963420357035),(11558711371827932,12238635570170752),(-11839963420357035,-11004074432814798),(1078932046472762,2719696793371278),(-3213015692233890,-2152720621883098)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (880,11463,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(67205258644270184,68384298269608258),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(14235170816544685,16318180760227669),(-12378143575827809,-11839963420357035),(11558711371827932,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(67205258644270184,68384298269608258),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(14235170816544685,16318180760227669),(-12378143575827809,-11839963420357035),(11558711371827932,12238635570170752),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(67205258644270184,67794778456939221),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(14235170816544685,16318180760227669),(-12378143575827809,-11839963420357035),(11558711371827932,12238635570170752),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨41038940928971264,[2, 7, 3, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31018653108956672,[0, 2, 7, 3, 1, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit

def boxR14LR : Box := [(67794778456939221,68384298269608258),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(14235170816544685,16318180760227669),(-12378143575827809,-11839963420357035),(11558711371827932,12238635570170752),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(67794778456939221,68384298269608258),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(14235170816544685,16318180760227669),(-12378143575827809,-11839963420357035),(11558711371827932,11898673470999342),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LRLL : Box := [(67794778456939221,68384298269608258),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(14235170816544685,16318180760227669),(-12378143575827809,-11839963420357035),(11558711371827932,11898673470999342),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLL : EfficientHigh.check ruleR14LRLL boxR14LRLL = true := by decide +kernel

theorem areaR14LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLL boxR14LRLL).symm.trans geometryR14LRLL) hit

def boxR14LRLR : Box := [(67794778456939221,68384298269608258),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(14235170816544685,16318180760227669),(-12378143575827809,-11839963420357035),(11558711371827932,11898673470999342),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLR : EfficientHigh.check ruleR14LRLR boxR14LRLR = true := by decide +kernel

theorem areaR14LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLR boxR14LRLR).symm.trans geometryR14LRLR) hit

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRL 2 hit with left | right
  · exact areaR14LRLL p w left
  · exact areaR14LRLR p w right

def boxR14LRR : Box := [(67794778456939221,68384298269608258),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(14235170816544685,16318180760227669),(-12378143575827809,-11839963420357035),(11898673470999342,12238635570170752),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨41038940928971264,[2, 7, 3, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31018653108956672,[0, 2, 7, 3, 1, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 0 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(67205258644270184,68384298269608258),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(14235170816544685,16318180760227669),(-12378143575827809,-11839963420357035),(11558711371827932,12238635570170752),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨41038940928971264,[2, 7, 3, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31018653108956672,[0, 2, 7, 3, 1, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (880,11463,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨42598135902611456,[7, 1, 8, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18827744921827328,[4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7240258501542400,[7, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2911428025152000,[7, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨339667306452736,[7, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨140359380342016,[7, 1, 12, 0, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨26239010301437184,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨7240210114855424,[7, 1, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨16069655475155968,[0, 9, 2, 7, 1, 11]⟩,.terminal⟩,⟨⟨22508718146479360,[0, 9, 2, 7, 3, 11]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (880,11500,7,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0880B004
