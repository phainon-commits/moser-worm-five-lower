import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0848B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-3152418858527694)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-3152418858527694)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨46979109203024384,[6, 2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨3137493550326016,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨21940991284577536,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-3152418858527694)]

def boxR00RL : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-3152418858527694)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨46979109203024384,[6, 2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨3137493550326016,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨21940991284577536,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-3152418858527694)]

def boxR00RRL : Box := [(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-3152418858527694)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨46979109203024384,[6, 2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨3137493550326016,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨21940991284577536,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-3152418858527694)]

def boxR00RRRL : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-12378143575827809,-11839963420357035),(0,1359848396685639),(-4305441243766195,-3152418858527694)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-12378143575827809,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-3152418858527694)]

def boxR00RRRRL : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-12378143575827809,-12109053498092422),(1359848396685639,2719696793371278),(-4305441243766195,-3152418858527694)]

def ruleR00RRRRL : FullHigh.Rule := .corner [⟨⟨46979109203024384,[6, 2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨3137493550326016,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨21940991284577536,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRRRL : EfficientHigh.check ruleR00RRRRL boxR00RRRRL = true := by decide +kernel

theorem areaR00RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRRL boxR00RRRRL).symm.trans geometryR00RRRRL) hit

def boxR00RRRRR : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-12109053498092422,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-3152418858527694)]

def ruleR00RRRRR : FullHigh.Rule := .corner [⟨⟨48266024766223104,[2, 1, 11, 5, 0, 9, 6]⟩,.terminal⟩,⟨⟨23791569271704832,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RRRRR : EfficientHigh.check ruleR00RRRRR boxR00RRRRR = true := by decide +kernel

theorem areaR00RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRRR boxR00RRRRR).symm.trans geometryR00RRRRR) hit

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRR 6 hit with left | right
  · exact areaR00RRRRL p w left
  · exact areaR00RRRRR p w right

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 7 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (848,1205,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(4759469388399736,4929450437985441),(-9687242798473938,-9149062643003164),(-509943148757115,-339962099171410),(-11301783264886261,-10763603109415486),(0,679924198342819),(-3229080932824647,-2430852126230393)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (848,1247,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,21222713256085320),(2719696793371278,4079289205454098),(-11366257517727637,-10763603109415486),(-2719696793371279,-1359848396685640),(-11756350670539184,-10365636943879353),(2719696793371278,5439393586742556),(-4305441243766195,-3522072154214443)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨22942006151659776,[6, 2, 7, 1, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1705229296511232,[2, 1, 4, 5, 0, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21041697163151872,[6, 2, 7, 1, 8, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26368661426605056,[6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (848,1342,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨24775881113542144,[2, 1, 8, 5, 0, 6]⟩,.terminal⟩,⟨⟨12690987542672896,[2, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨34590725381712896,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (848,1420,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨24103008386237696,[2, 1, 8, 5, 0, 6]⟩,.terminal⟩,⟨⟨4782514480614912,[2, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨43172071171075328,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (848,1420,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨31690156209435392,[6, 2, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨24707223243821824,[2, 1, 8, 5, 0, 6]⟩,.terminal⟩,⟨⟨15660214584670720,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (848,1420,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-10604117315955400,-9687242798473938),(-2719696793371279,-2039772595028460),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-3437779901284815)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (848,1443,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-10559161303611077,-9687242798473938),(-2719696793371279,-2039772595028460),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-3483035673220336)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (848,1446,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2407686330323139)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨8769814731562496,[6, 2, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨20740176014140160,[2, 1, 8, 5, 0, 6]⟩,.terminal⟩,⟨⟨32150254495105792,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨10397348797119488,[0, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (848,1461,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2806640405473531)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨34951714768006400,[2, 1, 11, 5, 0, 9, 6]⟩,.terminal⟩,⟨⟨37105879269921536,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (848,1461,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,5439393586742556),(-9687242798473938,-9552697759606245),(-679924198342820,0),(-11570873342621648,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,5439393586742556),(-9687242798473938,-9552697759606245),(-679924198342820,0),(-11570873342621648,-11436328303753955),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨47438843284218624,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨24618750753709312,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,5439393586742556),(-9687242798473938,-9552697759606245),(-679924198342820,0),(-11436328303753955,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,5439393586742556),(-9687242798473938,-9552697759606245),(-679924198342820,-339962099171410),(-11436328303753955,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,5439393586742556),(-9687242798473938,-9552697759606245),(-339962099171410,0),(-11436328303753955,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,5099431487571146),(-9687242798473938,-9552697759606245),(-339962099171410,0),(-11436328303753955,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10RRLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,5099431487571146),(-9687242798473938,-9552697759606245),(-339962099171410,0),(-11436328303753955,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def ruleR10RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RRLL : EfficientHigh.check ruleR10RRLL boxR10RRLL = true := by decide +kernel

theorem areaR10RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLL boxR10RRLL).symm.trans geometryR10RRLL) hit

def boxR10RRLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,5099431487571146),(-9687242798473938,-9552697759606245),(-339962099171410,0),(-11436328303753955,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10RRLRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,5099431487571146),(-9687242798473938,-9552697759606245),(-339962099171410,0),(-11436328303753955,-11369055784320108),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10RRLRL : FullHigh.Rule := .corner [⟨⟨47438843284218624,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨24618750753709312,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR10RRLRL : EfficientHigh.check ruleR10RRLRL boxR10RRLRL = true := by decide +kernel

theorem areaR10RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRL boxR10RRLRL).symm.trans geometryR10RRLRL) hit

def boxR10RRLRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,5099431487571146),(-9687242798473938,-9552697759606245),(-339962099171410,0),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10RRLRRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,5099431487571146),(-9687242798473938,-9552697759606245),(-339962099171410,-169981049585705),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10RRLRRL : FullHigh.Rule := .corner [⟨⟨312312564500736,[2, 1, 11, 4, 12, 0, 9, 6]⟩,.terminal⟩,⟨⟨47499535529134592,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨24245745944292608,[2, 1, 4, 12, 0, 9, 6]⟩,.terminal⟩] .done

theorem geometryR10RRLRRL : EfficientHigh.check ruleR10RRLRRL boxR10RRLRRL = true := by decide +kernel

theorem areaR10RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRL boxR10RRLRRL).symm.trans geometryR10RRLRRL) hit

def boxR10RRLRRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,5099431487571146),(-9687242798473938,-9552697759606245),(-169981049585705,0),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10RRLRRRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,4929450437985441),(-9687242798473938,-9552697759606245),(-169981049585705,0),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10RRLRRRLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,4929450437985441),(-9687242798473938,-9552697759606245),(-169981049585705,0),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

def boxR10RRLRRRLLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,4929450437985441),(-9687242798473938,-9619970279040092),(-169981049585705,0),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

def boxR10RRLRRRLLLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,4929450437985441),(-9687242798473938,-9619970279040092),(-169981049585705,-84990524792853),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

def ruleR10RRLRRRLLLL : FullHigh.Rule := .corner [⟨⟨422072263396864,[2, 1, 11, 4, 12, 0, 9, 6]⟩,.terminal⟩,⟨⟨47272548693085952,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨24362973081445120,[2, 1, 4, 12, 0, 9, 6]⟩,.terminal⟩] .done

theorem geometryR10RRLRRRLLLL : EfficientHigh.check ruleR10RRLRRRLLLL boxR10RRLRRRLLLL = true := by decide +kernel

theorem areaR10RRLRRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRRLLLL boxR10RRLRRRLLLL).symm.trans geometryR10RRLRRRLLLL) hit

def boxR10RRLRRRLLLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,4929450437985441),(-9687242798473938,-9619970279040092),(-84990524792853,0),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

def boxR10RRLRRRLLLRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,4844459913192588),(-9687242798473938,-9619970279040092),(-84990524792853,0),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

def boxR10RRLRRRLLLRLL : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,4844459913192588),(-9687242798473938,-9619970279040092),(-84990524792853,0),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

def ruleR10RRLRRRLLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLRRRLLLRLL : EfficientHigh.check ruleR10RRLRRRLLLRLL boxR10RRLRRRLLLRLL = true := by decide +kernel

theorem areaR10RRLRRRLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRRLLLRLL boxR10RRLRRRLLLRLL).symm.trans geometryR10RRLRRRLLLRLL) hit

def boxR10RRLRRRLLLRLR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,4844459913192588),(-9687242798473938,-9619970279040092),(-84990524792853,0),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

def ruleR10RRLRRRLLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RRLRRRLLLRLR : EfficientHigh.check ruleR10RRLRRRLLLRLR boxR10RRLRRRLLLRLR = true := by decide +kernel

theorem areaR10RRLRRRLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRRLLLRLR boxR10RRLRRRLLLRLR).symm.trans geometryR10RRLRRRLLLRLR) hit

theorem areaR10RRLRRRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRRRLLLRL 0 hit with left | right
  · exact areaR10RRLRRRLLLRLL p w left
  · exact areaR10RRLRRRLLLRLR p w right

def boxR10RRLRRRLLLRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4844459913192588,4929450437985441),(-9687242798473938,-9619970279040092),(-84990524792853,0),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

def ruleR10RRLRRRLLLRR : FullHigh.Rule := .corner [⟨⟨442583314379520,[2, 1, 11, 4, 12, 0, 9, 6]⟩,.terminal⟩,⟨⟨47348346028614656,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨24266664694933760,[2, 1, 4, 12, 0, 9, 6]⟩,.terminal⟩] .done

theorem geometryR10RRLRRRLLLRR : EfficientHigh.check ruleR10RRLRRRLLLRR boxR10RRLRRRLLLRR = true := by decide +kernel

theorem areaR10RRLRRRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRRLLLRR boxR10RRLRRRLLLRR).symm.trans geometryR10RRLRRRLLLRR) hit

theorem areaR10RRLRRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRRRLLLR 3 hit with left | right
  · exact areaR10RRLRRRLLLRL p w left
  · exact areaR10RRLRRRLLLRR p w right

theorem areaR10RRLRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRRRLLL 5 hit with left | right
  · exact areaR10RRLRRRLLLL p w left
  · exact areaR10RRLRRRLLLR p w right

def boxR10RRLRRRLLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,4929450437985441),(-9619970279040092,-9552697759606245),(-169981049585705,0),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

def ruleR10RRLRRRLLR : FullHigh.Rule := .corner [⟨⟨47438843284218624,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨24618750753709312,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR10RRLRRRLLR : EfficientHigh.check ruleR10RRLRRRLLR boxR10RRLRRRLLR = true := by decide +kernel

theorem areaR10RRLRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRRLLR boxR10RRLRRRLLR).symm.trans geometryR10RRLRRRLLR) hit

theorem areaR10RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRRRLL 4 hit with left | right
  · exact areaR10RRLRRRLLL p w left
  · exact areaR10RRLRRRLLR p w right

def boxR10RRLRRRLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4759469388399736,4929450437985441),(-9687242798473938,-9552697759606245),(-169981049585705,0),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-2690900777353873,-2152720621883098)]

def ruleR10RRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RRLRRRLR : EfficientHigh.check ruleR10RRLRRRLR boxR10RRLRRRLR = true := by decide +kernel

theorem areaR10RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRRLR boxR10RRLRRRLR).symm.trans geometryR10RRLRRRLR) hit

theorem areaR10RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRRRL 8 hit with left | right
  · exact areaR10RRLRRRLL p w left
  · exact areaR10RRLRRRLR p w right

def boxR10RRLRRRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4929450437985441,5099431487571146),(-9687242798473938,-9552697759606245),(-169981049585705,0),(-11369055784320108,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10RRLRRRR : FullHigh.Rule := .corner [⟨⟨353370815268608,[2, 1, 11, 4, 12, 0, 9, 6]⟩,.terminal⟩,⟨⟨47651994864842240,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨24052228357817088,[2, 1, 4, 12, 0, 9, 6]⟩,.terminal⟩] .done

theorem geometryR10RRLRRRR : EfficientHigh.check ruleR10RRLRRRR boxR10RRLRRRR = true := by decide +kernel

theorem areaR10RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRRR boxR10RRLRRRR).symm.trans geometryR10RRLRRRR) hit

theorem areaR10RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRRR 3 hit with left | right
  · exact areaR10RRLRRRL p w left
  · exact areaR10RRLRRRR p w right

theorem areaR10RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRR 5 hit with left | right
  · exact areaR10RRLRRL p w left
  · exact areaR10RRLRRR p w right

theorem areaR10RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLR 6 hit with left | right
  · exact areaR10RRLRL p w left
  · exact areaR10RRLRR p w right

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRL 7 hit with left | right
  · exact areaR10RRLL p w left
  · exact areaR10RRLR p w right

def boxR10RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(5099431487571146,5439393586742556),(-9687242798473938,-9552697759606245),(-339962099171410,0),(-11436328303753955,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (848,1682,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨60120154040117248,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨11937439997810688,[6, 2, 1, 11, 12, 0]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (848,1784,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-297293059753861)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,-297293059753861)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-297293059753861)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨70180183161293824,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨1877410876634112,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (848,1789,9,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨34491222849499904,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩,⟨⟨37566371188428032,[6, 2, 10, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (848,1811,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(14148475504056880,21222713256085320),(4079545190056917,5439393586742556),(-10745280304403522,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9806416691525444),(2719696793371278,5439393586742556),(-4305441243766195,-3253238241225860)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨24826491726836736,[1, 11, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨6729587809169920,[2, 1, 8, 5, 0, 6]⟩,.terminal⟩,⟨⟨40501514501921280,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (848,1831,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(14148475504056880,21222713256085320),(5439393586742556,6799241983428195),(-9898658338229337,-8610882487532389),(-1359848396685640,0),(-12691212204644394,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-3163653358014147)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (848,1893,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0848B002
