import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0784B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (784,10835,12,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨50088277704516352,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨11216538516903424,[4, 0, 6, 2, 7, 10, 11]⟩,.terminal⟩,⟨⟨10752777816508160,[1, 4, 0, 6, 2, 7, 10]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (784,10837,15,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨2065178253074944,[7, 1, 11, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨46775308171974144,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨23217107612878848,[7, 1, 11, 4, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (784,10944,18,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨25282285865954048,[7, 1, 11, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨46775308171973888,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (784,10944,34,0) = some boxR03 := by native_decide

def boxR04 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-10225422953944712),(-5236925438438847,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,4855343728635059),(-4233045699612229,-2217075259118370)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (784,11002,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(348848349146902460,349290489006404238),(12379916066049770,14148475504056880),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2870788957989856)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨37723702535207936,[2, 7, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨34333891502720000,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (784,11345,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(348406209287400683,348848349146902460),(12379916066049770,14148475504056880),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2883485506059339)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨37770282606270976,[2, 7, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨34287311431656960,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (784,11345,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9149062643003164,-8879972565267777),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9149062643003164,-8879972565267777),(-2719696793371279,-1359848396685640),(-11301783264886261,-11032693187150874),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨61329810812109568,[7, 1, 3, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8171688549285376,[7, 1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2556094676532992,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9149062643003164,-8879972565267777),(-2719696793371279,-1359848396685640),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9149062643003164,-8879972565267777),(-2719696793371279,-1359848396685640),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨9232200119161600,[7, 1, 11, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨62825393918766336,[7, 1, 3, 4, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit

def boxR07LRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9149062643003164,-8879972565267777),(-2719696793371279,-1359848396685640),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LRRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9149062643003164,-8879972565267777),(-2719696793371279,-1359848396685640),(-11032693187150874,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR07LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LRRL : EfficientHigh.check ruleR07LRRL boxR07LRRL = true := by decide +kernel

theorem areaR07LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRRL boxR07LRRL).symm.trans geometryR07LRRL) hit

def boxR07LRRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9149062643003164,-8879972565267777),(-2719696793371279,-1359848396685640),(-11032693187150874,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR07LRRR : EfficientHigh.check ruleR07LRRR boxR07LRRR = true := by decide +kernel

theorem areaR07LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRRR boxR07LRRR).symm.trans geometryR07LRRR) hit

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRR 7 hit with left | right
  · exact areaR07LRRL p w left
  · exact areaR07LRRR p w right

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-8879972565267777,-8610882487532389),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨61329810812109568,[7, 1, 3, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8171688549285376,[7, 1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2556094676532992,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (784,11347,22,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-11301783264886261,-11032693187150874),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit

def boxR08LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LRLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-11032693187150874,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR08LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08LRLL : EfficientHigh.check ruleR08LRLL boxR08LRLL = true := by decide +kernel

theorem areaR08LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLL boxR08LRLL).symm.trans geometryR08LRLL) hit

def boxR08LRLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-11032693187150874,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR08LRLR : EfficientHigh.check ruleR08LRLR boxR08LRLR = true := by decide +kernel

theorem areaR08LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLR boxR08LRLR).symm.trans geometryR08LRLR) hit

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRL 7 hit with left | right
  · exact areaR08LRLL p w left
  · exact areaR08LRLR p w right

def boxR08LRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LRRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-11032693187150874,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08LRRLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-11032693187150874,-10898148148283180),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR08LRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08LRRLL : EfficientHigh.check ruleR08LRRLL boxR08LRRLL = true := by decide +kernel

theorem areaR08LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLL boxR08LRRLL).symm.trans geometryR08LRRLL) hit

def boxR08LRRLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08LRRLRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR08LRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08LRRLRL : EfficientHigh.check ruleR08LRRLRL boxR08LRRLRL = true := by decide +kernel

theorem areaR08LRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRL boxR08LRRLRL).symm.trans geometryR08LRRLRL) hit

def boxR08LRRLRR : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08LRRLRRL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR08LRRLRRL : FullHigh.Rule := .corner [⟨⟨3625399581246464,[4, 0, 9, 6, 2, 7, 1, 11]⟩,.terminal⟩,⟨⟨66958236201292288,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨1473958255389184,[2, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩] .done

theorem geometryR08LRRLRRL : EfficientHigh.check ruleR08LRRLRRL boxR08LRRLRRL = true := by decide +kernel

theorem areaR08LRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRRL boxR08LRRLRRL).symm.trans geometryR08LRRLRRL) hit

def boxR08LRRLRRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08LRRLRRRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR08LRRLRRRLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-9014517604135471),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR08LRRLRRRLLL : Box := [(74279496396298625,74869016208967662),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-9014517604135471),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR08LRRLRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08LRRLRRRLLL : EfficientHigh.check ruleR08LRRLRRRLLL boxR08LRRLRRRLLL = true := by decide +kernel

theorem areaR08LRRLRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRRRLLL boxR08LRRLRRRLLL).symm.trans geometryR08LRRLRRRLLL) hit

def boxR08LRRLRRRLLR : Box := [(74869016208967662,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-9014517604135471),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR08LRRLRRRLLRL : Box := [(74869016208967662,75458536021636699),(349290489006404238,349732628865906015),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-9014517604135471),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR08LRRLRRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08LRRLRRRLLRL : EfficientHigh.check ruleR08LRRLRRRLLRL boxR08LRRLRRRLLRL = true := by decide +kernel

theorem areaR08LRRLRRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRRRLLRL boxR08LRRLRRRLLRL).symm.trans geometryR08LRRLRRRLLRL) hit

def boxR08LRRLRRRLLRR : Box := [(74869016208967662,75458536021636699),(349732628865906015,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-9014517604135471),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR08LRRLRRRLLRR : FullHigh.Rule := .corner [⟨⟨3706218571220736,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨66714147421737216,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨1637228044969984,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (2,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done)) .done)

theorem geometryR08LRRLRRRLLRR : EfficientHigh.check ruleR08LRRLRRRLLRR boxR08LRRLRRRLLRR = true := by decide +kernel

theorem areaR08LRRLRRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRRRLLRR boxR08LRRLRRRLLRR).symm.trans geometryR08LRRLRRRLLRR) hit

theorem areaR08LRRLRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLRRRLLR 1 hit with left | right
  · exact areaR08LRRLRRRLLRL p w left
  · exact areaR08LRRLRRRLLRR p w right

theorem areaR08LRRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLRRRLL 0 hit with left | right
  · exact areaR08LRRLRRRLLL p w left
  · exact areaR08LRRLRRRLLR p w right

def boxR08LRRLRRRLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9014517604135471,-8879972565267777),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR08LRRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08LRRLRRRLR : EfficientHigh.check ruleR08LRRLRRRLR boxR08LRRLRRRLR = true := by decide +kernel

theorem areaR08LRRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRRRLR boxR08LRRLRRRLR).symm.trans geometryR08LRRLRRRLR) hit

theorem areaR08LRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLRRRL 4 hit with left | right
  · exact areaR08LRRLRRRLL p w left
  · exact areaR08LRRLRRRLR p w right

def boxR08LRRLRRRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR08LRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08LRRLRRRR : EfficientHigh.check ruleR08LRRLRRRR boxR08LRRLRRRR = true := by decide +kernel

theorem areaR08LRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRRRR boxR08LRRLRRRR).symm.trans geometryR08LRRLRRRR) hit

theorem areaR08LRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLRRR 8 hit with left | right
  · exact areaR08LRRLRRRL p w left
  · exact areaR08LRRLRRRR p w right

theorem areaR08LRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLRR 1 hit with left | right
  · exact areaR08LRRLRRL p w left
  · exact areaR08LRRLRRR p w right

theorem areaR08LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLR 1 hit with left | right
  · exact areaR08LRRLRL p w left
  · exact areaR08LRRLRR p w right

theorem areaR08LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRL 6 hit with left | right
  · exact areaR08LRRLL p w left
  · exact areaR08LRRLR p w right

def boxR08LRRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-11032693187150874,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR08LRRR : EfficientHigh.check ruleR08LRRR boxR08LRRR = true := by decide +kernel

theorem areaR08LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRR boxR08LRRR).symm.trans geometryR08LRRR) hit

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRR 7 hit with left | right
  · exact areaR08LRRL p w left
  · exact areaR08LRRR p w right

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 0 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-8879972565267777,-8610882487532389),(-5439393586742557,-4079545190056918),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (784,11348,15,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-11301783264886261,-11032693187150874),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LRLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-11032693187150874,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR09LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09LRLL : EfficientHigh.check ruleR09LRLL boxR09LRLL = true := by decide +kernel

theorem areaR09LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLL boxR09LRLL).symm.trans geometryR09LRLL) hit

def boxR09LRLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-11032693187150874,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR09LRLR : EfficientHigh.check ruleR09LRLR boxR09LRLR = true := by decide +kernel

theorem areaR09LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLR boxR09LRLR).symm.trans geometryR09LRLR) hit

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRL 7 hit with left | right
  · exact areaR09LRLL p w left
  · exact areaR09LRLR p w right

def boxR09LRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LRRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-11032693187150874,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR09LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09LRRL : EfficientHigh.check ruleR09LRRL boxR09LRRL = true := by decide +kernel

theorem areaR09LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRL boxR09LRRL).symm.trans geometryR09LRRL) hit

def boxR09LRRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-11032693187150874,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR09LRRR : EfficientHigh.check ruleR09LRRR boxR09LRRR = true := by decide +kernel

theorem areaR09LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRR boxR09LRRR).symm.trans geometryR09LRRR) hit

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRR 7 hit with left | right
  · exact areaR09LRRL p w left
  · exact areaR09LRRR p w right

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 0 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-8879972565267777,-8610882487532389),(-4079545190056918,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (784,11348,18,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-1359848396685640,-226920892840481),(-9066681357467421,-8610882487532389),(-6748051007615757,-5439393586742557),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-3028370989815460)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨69112826382625280,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨262020829736704,[6, 2, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2682746825565952,[6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (784,11393,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(71921417145622478,73100456770960552),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9418152720738551,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9956332876209325),(2719696793371278,4643294802628066),(-3640903053118331,-2152720621883098)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (784,11415,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3525394729875533,-2152720621883098)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (784,11423,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-10225422953944712,-9956332876209325),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-10225422953944712,-9956332876209325),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨70137190524111360,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1920403513816576,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-9418152720738551,-9149062643003164),(-1359848396685640,0),(-10225422953944712,-9956332876209325),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,347079789708895350),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-9418152720738551,-9149062643003164),(-1359848396685640,0),(-10225422953944712,-9956332876209325),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit

def boxR13LRR : Box := [(73100456770960552,75458536021636699),(347079789708895350,347521929568397128),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-9418152720738551,-9149062643003164),(-1359848396685640,0),(-10225422953944712,-9956332876209325),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LRRL : Box := [(73100456770960552,75458536021636699),(347079789708895350,347521929568397128),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-9418152720738551,-9149062643003164),(-1359848396685640,0),(-10225422953944712,-9956332876209325),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR13LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR13LRRL : EfficientHigh.check ruleR13LRRL boxR13LRRL = true := by decide +kernel

theorem areaR13LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRRL boxR13LRRL).symm.trans geometryR13LRRL) hit

def boxR13LRRR : Box := [(73100456770960552,75458536021636699),(347079789708895350,347521929568397128),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-9418152720738551,-9149062643003164),(-1359848396685640,0),(-10225422953944712,-9956332876209325),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LRRR : EfficientHigh.check ruleR13LRRR boxR13LRRR = true := by decide +kernel

theorem areaR13LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRRR boxR13LRRR).symm.trans geometryR13LRRR) hit

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRR 8 hit with left | right
  · exact areaR13LRRL p w left
  · exact areaR13LRRR p w right

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-9956332876209325,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨70137190524111360,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1920403513816576,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (784,11428,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-1359848396685640,0),(-8879972565267777,-8610882487532389),(-2719696793371279,-1359848396685640),(-10225422953944712,-9956332876209325),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-1359848396685640,0),(-8879972565267777,-8610882487532389),(-2719696793371279,-1359848396685640),(-10225422953944712,-9956332876209325),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨40499716704738816,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨26969568942875904,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4588308390313216,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-1359848396685640,0),(-8879972565267777,-8610882487532389),(-2719696793371279,-1359848396685640),(-10225422953944712,-9956332876209325),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-1359848396685640,0),(-8879972565267777,-8610882487532389),(-2719696793371279,-1359848396685640),(-10225422953944712,-10090877915077019),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR14RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-1359848396685640,0),(-8879972565267777,-8745427526400083),(-2719696793371279,-1359848396685640),(-10225422953944712,-10090877915077019),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨40499716704738816,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨26969568942875904,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4588308390313216,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit

def boxR14RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-1359848396685640,0),(-8745427526400083,-8610882487532389),(-2719696793371279,-1359848396685640),(-10225422953944712,-10090877915077019),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR14RLRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-1359848396685640,-679924198342820),(-8745427526400083,-8610882487532389),(-2719696793371279,-1359848396685640),(-10225422953944712,-10090877915077019),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR14RLRLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(-1359848396685640,-679924198342820),(-8745427526400083,-8610882487532389),(-2719696793371279,-1359848396685640),(-10225422953944712,-10090877915077019),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14RLRLL : FullHigh.Rule := .corner [⟨⟨23679348782180096,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨21098135705804288,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨15883204447486976,[6, 2, 7, 10, 1, 3, 5, 4, 12, 0]⟩,.terminal⟩,⟨⟨11396905102456576,[7, 1, 3, 5, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR14RLRLL : EfficientHigh.check ruleR14RLRLL boxR14RLRLL = true := by decide +kernel

theorem areaR14RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLL boxR14RLRLL).symm.trans geometryR14RLRLL) hit

def boxR14RLRLR : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(6189958033024885,7074237752028440),(-1359848396685640,-679924198342820),(-8745427526400083,-8610882487532389),(-2719696793371279,-1359848396685640),(-10225422953944712,-10090877915077019),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14RLRLR : FullHigh.Rule := .corner [⟨⟨40499716704738816,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨26969568942875904,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4588308390313216,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR14RLRLR : EfficientHigh.check ruleR14RLRLR boxR14RLRLR = true := by decide +kernel

theorem areaR14RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLR boxR14RLRLR).symm.trans geometryR14RLRLR) hit

theorem areaR14RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRL 1 hit with left | right
  · exact areaR14RLRLL p w left
  · exact areaR14RLRLR p w right

def boxR14RLRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-679924198342820,0),(-8745427526400083,-8610882487532389),(-2719696793371279,-1359848396685640),(-10225422953944712,-10090877915077019),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR14RLRRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(-679924198342820,0),(-8745427526400083,-8610882487532389),(-2719696793371279,-1359848396685640),(-10225422953944712,-10090877915077019),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14RLRRL : FullHigh.Rule := .corner [⟨⟨31632886575644160,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨24022017050981376,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨10400743726718976,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨6001946684583424,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR14RLRRL : EfficientHigh.check ruleR14RLRRL boxR14RLRRL = true := by decide +kernel

theorem areaR14RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRL boxR14RLRRL).symm.trans geometryR14RLRRL) hit

def boxR14RLRRR : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(6189958033024885,7074237752028440),(-679924198342820,0),(-8745427526400083,-8610882487532389),(-2719696793371279,-1359848396685640),(-10225422953944712,-10090877915077019),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14RLRRR : FullHigh.Rule := .corner [⟨⟨40499716704738816,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨26969568942875904,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4588308390313216,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR14RLRRR : EfficientHigh.check ruleR14RLRRR boxR14RLRRR = true := by decide +kernel

theorem areaR14RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRR boxR14RLRRR).symm.trans geometryR14RLRRR) hit

theorem areaR14RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRR 1 hit with left | right
  · exact areaR14RLRRL p w left
  · exact areaR14RLRRR p w right

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLR 3 hit with left | right
  · exact areaR14RLRL p w left
  · exact areaR14RLRR p w right

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-1359848396685640,0),(-8879972565267777,-8610882487532389),(-2719696793371279,-1359848396685640),(-10090877915077019,-9956332876209325),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨40499716704738816,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨26969568942875904,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4588308390313216,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (784,11437,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(346637649849393573,347079789708895350),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8879972565267777,-8610882487532389),(-8159090380113836,-6799241983428197),(-9687242798473938,-9418152720738551),(0,1663512969048320),(-3293957987616695,-2152720621883098)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (784,11444,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0784B004
