import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0880B010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-448243631200155)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (880,12692,9,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-425665104684311)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (880,12692,10,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-400740382906592)]

def boxR02L : Box := [(73100456770960552,73689976583629588),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-400740382906592)]

def boxR02LL : Box := [(73100456770960552,73689976583629588),(345753370130390018,346195509989891795),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-400740382906592)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨68067400061017600,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨3990193976910336,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit

def boxR02LR : Box := [(73100456770960552,73689976583629588),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-400740382906592)]

def boxR02LRL : Box := [(73100456770960552,73689976583629588),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8341792409797002),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-400740382906592)]

def boxR02LRLL : Box := [(73100456770960552,73689976583629588),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8341792409797002),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1276730502394845)]

def ruleR02LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LRLL : EfficientHigh.check ruleR02LRLL boxR02LRLL = true := by decide +kernel

theorem areaR02LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLL boxR02LRLL).symm.trans geometryR02LRLL) hit

def boxR02LRLR : Box := [(73100456770960552,73689976583629588),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8341792409797002),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-1276730502394845,-400740382906592)]

def ruleR02LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LRLR : EfficientHigh.check ruleR02LRLR boxR02LRLR = true := by decide +kernel

theorem areaR02LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLR boxR02LRLR).symm.trans geometryR02LRLR) hit

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRL 8 hit with left | right
  · exact areaR02LRLL p w left
  · exact areaR02LRLR p w right

def boxR02LRR : Box := [(73100456770960552,73689976583629588),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8341792409797002,-8072702332061615),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-400740382906592)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨68067400061017600,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨3990193976910336,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 4 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73689976583629588,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-400740382906592)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨68067400061017600,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨3990193976910336,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (880,12692,18,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (880,12696,10,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨58189341513392896,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨13868252524535040,[7, 1, 11, 5, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (880,12696,22,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6996342021120067,-6458161865649292),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨24411814195683584,[7, 1, 3, 4, 5, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨23740453107183360,[7, 1, 3, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7912811545801728,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨15992515189259264,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (880,12758,10,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-7534522176590841,-7265432098855454),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 5]⟩,(.rotate 6 .terminal)⟩] (.branch (2,3) (.branch (1,1) (.branch (0,3) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done) .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit

def boxR06LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-7265432098855454,-6996342021120067),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨24411814195683584,[7, 1, 3, 4, 5, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨23740453107183360,[7, 1, 3, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7912811545801728,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨15992515189259264,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6996342021120067,-6458161865649292),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨24411814195683584,[7, 1, 3, 4, 5, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨23740453107183360,[7, 1, 3, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7912811545801728,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨15992515189259264,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (880,12758,11,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(20397725950284586,21757574346970226),(-8411723223946900,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (880,12784,24,0) = some boxR07 := by native_decide

def boxR08 : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(16948695516698644,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-672007680845835)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (880,12858,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5779355685913965),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(64847179393594037,65436699206263074),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5779355685913965),(-3229080932824647,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨46261840444902144,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18998194756025344,[10, 11, 1, 4, 0, 2]⟩,.terminal⟩,⟨⟨6797558837000448,[10, 11, 1, 4, 12, 0, 2]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5779355685913965),(-3229080932824647,-2152720621883098)]

def boxR09RL : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5779355685913965),(-3229080932824647,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨46261840444902144,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18998194756025344,[10, 11, 1, 4, 0, 2]⟩,.terminal⟩,⟨⟨6797558837000448,[10, 11, 1, 4, 12, 0, 2]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5779355685913965),(-3229080932824647,-2152720621883098)]

def boxR09RRL : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15638256561884849,15978218661056259),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5779355685913965),(-3229080932824647,-2152720621883098)]

def boxR09RRLL : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15638256561884849,15978218661056259),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(5439393586742556,5779355685913965),(-3229080932824647,-2152720621883098)]

def ruleR09RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09RRLL : EfficientHigh.check ruleR09RRLL boxR09RRLL = true := by decide +kernel

theorem areaR09RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLL boxR09RRLL).symm.trans geometryR09RRLL) hit

def boxR09RRLR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15638256561884849,15978218661056259),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5779355685913965),(-3229080932824647,-2152720621883098)]

def boxR09RRLRL : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15638256561884849,15978218661056259),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]

def boxR09RRLRLL : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15638256561884849,15808237611470554),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]

def ruleR09RRLRLL : FullHigh.Rule := .corner [⟨⟨46261840444902144,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18998194756025344,[10, 11, 1, 4, 0, 2]⟩,.terminal⟩,⟨⟨6797558837000448,[10, 11, 1, 4, 12, 0, 2]⟩,.terminal⟩] .done

theorem geometryR09RRLRLL : EfficientHigh.check ruleR09RRLRLL boxR09RRLRLL = true := by decide +kernel

theorem areaR09RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRLL boxR09RRLRLL).symm.trans geometryR09RRLRLL) hit

def boxR09RRLRLR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15808237611470554,15978218661056259),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]

def boxR09RRLRLRL : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15808237611470554,15978218661056259),(-9687242798473938,-9149062643003164),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]

def ruleR09RRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09RRLRLRL : EfficientHigh.check ruleR09RRLRLRL boxR09RRLRLRL = true := by decide +kernel

theorem areaR09RRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRLRL boxR09RRLRLRL).symm.trans geometryR09RRLRLRL) hit

def boxR09RRLRLRR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15808237611470554,15978218661056259),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]

def ruleR09RRLRLRR : FullHigh.Rule := .corner [⟨⟨46261840444902144,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18998194756025344,[10, 11, 1, 4, 0, 2]⟩,.terminal⟩,⟨⟨6797558837000448,[10, 11, 1, 4, 12, 0, 2]⟩,.terminal⟩] .done

theorem geometryR09RRLRLRR : EfficientHigh.check ruleR09RRLRLRR boxR09RRLRLRR = true := by decide +kernel

theorem areaR09RRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRLRR boxR09RRLRLRR).symm.trans geometryR09RRLRLRR) hit

theorem areaR09RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLRLR 4 hit with left | right
  · exact areaR09RRLRLRL p w left
  · exact areaR09RRLRLRR p w right

theorem areaR09RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLRL 3 hit with left | right
  · exact areaR09RRLRLL p w left
  · exact areaR09RRLRLR p w right

def boxR09RRLRR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15638256561884849,15978218661056259),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5609374636328260,5779355685913965),(-3229080932824647,-2152720621883098)]

def ruleR09RRLRR : FullHigh.Rule := .corner [⟨⟨46261840444902144,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18998194756025344,[10, 11, 1, 4, 0, 2]⟩,.terminal⟩,⟨⟨6797558837000448,[10, 11, 1, 4, 12, 0, 2]⟩,.terminal⟩] .done

theorem geometryR09RRLRR : EfficientHigh.check ruleR09RRLRR boxR09RRLRR = true := by decide +kernel

theorem areaR09RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRR boxR09RRLRR).symm.trans geometryR09RRLRR) hit

theorem areaR09RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLR 7 hit with left | right
  · exact areaR09RRLRL p w left
  · exact areaR09RRLRR p w right

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRL 5 hit with left | right
  · exact areaR09RRLL p w left
  · exact areaR09RRLR p w right

def boxR09RRR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15978218661056259,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5779355685913965),(-3229080932824647,-2152720621883098)]

def boxR09RRRL : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15978218661056259,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(5439393586742556,5779355685913965),(-3229080932824647,-2152720621883098)]

def ruleR09RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRL : EfficientHigh.check ruleR09RRRL boxR09RRRL = true := by decide +kernel

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRL boxR09RRRL).symm.trans geometryR09RRRL) hit

def boxR09RRRR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15978218661056259,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5779355685913965),(-3229080932824647,-2152720621883098)]

def boxR09RRRRL : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15978218661056259,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]

def boxR09RRRRLL : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15978218661056259,16148199710641964),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]

def boxR09RRRRLLL : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15978218661056259,16148199710641964),(-9687242798473938,-9149062643003164),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]

def ruleR09RRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09RRRRLLL : EfficientHigh.check ruleR09RRRRLLL boxR09RRRRLLL = true := by decide +kernel

theorem areaR09RRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRLLL boxR09RRRRLLL).symm.trans geometryR09RRRRLLL) hit

def boxR09RRRRLLR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15978218661056259,16148199710641964),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]

def ruleR09RRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09RRRRLLR : EfficientHigh.check ruleR09RRRRLLR boxR09RRRRLLR = true := by decide +kernel

theorem areaR09RRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRLLR boxR09RRRRLLR).symm.trans geometryR09RRRRLLR) hit

theorem areaR09RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRRLL 4 hit with left | right
  · exact areaR09RRRRLLL p w left
  · exact areaR09RRRRLLR p w right

def boxR09RRRRLR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16148199710641964,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]

def boxR09RRRRLRL : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16148199710641964,16318180760227669),(-9687242798473938,-9149062643003164),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]

def ruleR09RRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09RRRRLRL : EfficientHigh.check ruleR09RRRRLRL boxR09RRRRLRL = true := by decide +kernel

theorem areaR09RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRLRL boxR09RRRRLRL).symm.trans geometryR09RRRRLRL) hit

def boxR09RRRRLRR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16148199710641964,16318180760227669),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]

def ruleR09RRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09RRRRLRR : EfficientHigh.check ruleR09RRRRLRR boxR09RRRRLRR = true := by decide +kernel

theorem areaR09RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRLRR boxR09RRRRLRR).symm.trans geometryR09RRRRLRR) hit

theorem areaR09RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRRLR 4 hit with left | right
  · exact areaR09RRRRLRL p w left
  · exact areaR09RRRRLRR p w right

theorem areaR09RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRRL 3 hit with left | right
  · exact areaR09RRRRLL p w left
  · exact areaR09RRRRLR p w right

def boxR09RRRRR : Box := [(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(15978218661056259,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5609374636328260,5779355685913965),(-3229080932824647,-2152720621883098)]

def ruleR09RRRRR : FullHigh.Rule := .corner [⟨⟨46261840444902144,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18998194756025344,[10, 11, 1, 4, 0, 2]⟩,.terminal⟩,⟨⟨6797558837000448,[10, 11, 1, 4, 12, 0, 2]⟩,.terminal⟩] .done

theorem geometryR09RRRRR : EfficientHigh.check ruleR09RRRRR boxR09RRRRR = true := by decide +kernel

theorem areaR09RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRR boxR09RRRRR).symm.trans geometryR09RRRRR) hit

theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRR 7 hit with left | right
  · exact areaR09RRRRL p w left
  · exact areaR09RRRRR p w right

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 5 hit with left | right
  · exact areaR09RRRL p w left
  · exact areaR09RRRR p w right

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (880,12984,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6541676617139249),(5439393586742556,8159090380113834),(-11620659735782303,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (880,12987,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(64847179393594037,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12768142333191167,-10763603109415486),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,5779355685913965),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(64847179393594037,65436699206263074),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12768142333191167,-10763603109415486),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,5779355685913965),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨18773808631493376,[2, 10, 11, 1, 4, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨17883128209597440,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨8245434105233152,[4, 0, 6, 2, 7, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17481178439543808,[2, 10, 11, 4, 5, 0]⟩,.terminal⟩,⟨⟨7486487961983744,[10, 11, 1, 8, 4, 0, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2187556690076416,[8, 5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(65436699206263074,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12768142333191167,-10763603109415486),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,5779355685913965),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(65436699206263074,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12768142333191167,-10763603109415486),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,5609374636328260),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(65436699206263074,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-12768142333191167,-10763603109415486),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,5609374636328260),(-4305441243766195,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit

def boxR11RLR : Box := [(65436699206263074,66026219018932111),(350174768725407793,353711887601422013),(8842797190035550,10611356628042660),(17678029156913308,19037877553598947),(-12768142333191167,-10763603109415486),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,5609374636328260),(-4305441243766195,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨18773808631493376,[2, 10, 11, 1, 4, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨17883128209597440,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨8245434105233152,[4, 0, 6, 2, 7, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17481178439543808,[2, 10, 11, 4, 5, 0]⟩,.terminal⟩,⟨⟨7486487961983744,[10, 11, 1, 8, 4, 0, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2187556690076416,[8, 5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(65436699206263074,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12768142333191167,-10763603109415486),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(5609374636328260,5779355685913965),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨18773808631493376,[2, 10, 11, 1, 4, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨17883128209597440,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨8245434105233152,[4, 0, 6, 2, 7, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17481178439543808,[2, 10, 11, 4, 5, 0]⟩,.terminal⟩,⟨⟨7486487961983744,[10, 11, 1, 8, 4, 0, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2187556690076416,[8, 5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (880,13250,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(64847179393594037,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,5779355685913965),(-4305441243766195,-2152720621883098)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨18773808631493376,[2, 10, 11, 1, 4, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨17883128209597440,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨8245434105233152,[4, 0, 6, 2, 7, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17481178439543808,[2, 10, 11, 4, 5, 0]⟩,.terminal⟩,⟨⟨7486487961983744,[10, 11, 1, 8, 4, 0, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2187556690076416,[8, 5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,0) (.branch (2,3) .done .done) .done))

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (880,13250,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(63668139768255964,64847179393594037),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12916323731298583,-11839963420357035),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit

def boxR13RRR : Box := [(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRL : Box := [(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRLL : Box := [(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRLLL : Box := [(64847179393594037,65436699206263074),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRLLL : EfficientHigh.check ruleR13RRRLLL boxR13RRRLLL = true := by decide +kernel

theorem areaR13RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLLL boxR13RRRLLL).symm.trans geometryR13RRRLLL) hit

def boxR13RRRLLR : Box := [(65436699206263074,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRLLRL : Box := [(65436699206263074,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-11839963420357035,-11301783264886261),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRLLRL : EfficientHigh.check ruleR13RRRLLRL boxR13RRRLLRL = true := by decide +kernel

theorem areaR13RRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLLRL boxR13RRRLLRL).symm.trans geometryR13RRRLLRL) hit

def boxR13RRRLLRR : Box := [(65436699206263074,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-11301783264886261,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13RRRLLRR : EfficientHigh.check ruleR13RRRLLRR boxR13RRRLLRR = true := by decide +kernel

theorem areaR13RRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLLRR boxR13RRRLLRR).symm.trans geometryR13RRRLLRR) hit

theorem areaR13RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLLR 4 hit with left | right
  · exact areaR13RRRLLRL p w left
  · exact areaR13RRRLLRR p w right

theorem areaR13RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLL 0 hit with left | right
  · exact areaR13RRRLLL p w left
  · exact areaR13RRRLLR p w right

def boxR13RRRLR : Box := [(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(18357953355256127,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRLR : EfficientHigh.check ruleR13RRRLR boxR13RRRLR = true := by decide +kernel

theorem areaR13RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLR boxR13RRRLR).symm.trans geometryR13RRRLR) hit

theorem areaR13RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRL 3 hit with left | right
  · exact areaR13RRRLL p w left
  · exact areaR13RRRLR p w right

def boxR13RRRR : Box := [(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRRL : Box := [(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRRLL : Box := [(64847179393594037,65436699206263074),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRRLL : EfficientHigh.check ruleR13RRRRLL boxR13RRRRLL = true := by decide +kernel

theorem areaR13RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLL boxR13RRRRLL).symm.trans geometryR13RRRRLL) hit

def boxR13RRRRLR : Box := [(65436699206263074,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRRLRL : Box := [(65436699206263074,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-11839963420357035,-11301783264886261),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRRLRL : EfficientHigh.check ruleR13RRRRLRL boxR13RRRRLRL = true := by decide +kernel

theorem areaR13RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRL boxR13RRRRLRL).symm.trans geometryR13RRRRLRL) hit

def boxR13RRRRLRR : Box := [(65436699206263074,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-11301783264886261,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRRLRRL : Box := [(65436699206263074,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-11301783264886261,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRRLRRLL : Box := [(65436699206263074,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,18017991256084717),(-11301783264886261,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRRLRRLLL : Box := [(65436699206263074,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,18017991256084717),(-11301783264886261,-11032693187150874),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRRLRRLLL : EfficientHigh.check ruleR13RRRRLRRLLL boxR13RRRRLRRLLL = true := by decide +kernel

theorem areaR13RRRRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRRLLL boxR13RRRRLRRLLL).symm.trans geometryR13RRRRLRRLLL) hit

def boxR13RRRRLRRLLR : Box := [(65436699206263074,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,18017991256084717),(-11032693187150874,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRRLRRLLRL : Box := [(65436699206263074,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,18017991256084717),(-11032693187150874,-10763603109415486),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRRLRRLLRLL : Box := [(65436699206263074,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,18017991256084717),(-11032693187150874,-10763603109415486),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRRLRRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRLRRLLRLL : EfficientHigh.check ruleR13RRRRLRRLLRLL boxR13RRRRLRRLLRLL = true := by decide +kernel

theorem areaR13RRRRLRRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRRLLRLL boxR13RRRRLRRLLRLL).symm.trans geometryR13RRRRLRRLLRLL) hit

def boxR13RRRRLRRLLRLR : Box := [(65436699206263074,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,18017991256084717),(-11032693187150874,-10763603109415486),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRRLRRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRLRRLLRLR : EfficientHigh.check ruleR13RRRRLRRLLRLR boxR13RRRRLRRLLRLR = true := by decide +kernel

theorem areaR13RRRRLRRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRRLLRLR boxR13RRRRLRRLLRLR).symm.trans geometryR13RRRRLRRLLRLR) hit

theorem areaR13RRRRLRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRRLLRL 6 hit with left | right
  · exact areaR13RRRRLRRLLRLL p w left
  · exact areaR13RRRRLRRLLRLR p w right

def boxR13RRRRLRRLLRR : Box := [(65436699206263074,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,18017991256084717),(-11032693187150874,-10763603109415486),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRRLRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRLRRLLRR : EfficientHigh.check ruleR13RRRRLRRLLRR boxR13RRRRLRRLLRR = true := by decide +kernel

theorem areaR13RRRRLRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRRLLRR boxR13RRRRLRRLLRR).symm.trans geometryR13RRRRLRRLLRR) hit

theorem areaR13RRRRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRRLLR 5 hit with left | right
  · exact areaR13RRRRLRRLLRL p w left
  · exact areaR13RRRRLRRLLRR p w right

theorem areaR13RRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRRLL 4 hit with left | right
  · exact areaR13RRRRLRRLLL p w left
  · exact areaR13RRRRLRRLLR p w right

def boxR13RRRRLRRLR : Box := [(65436699206263074,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(18017991256084717,18357953355256127),(-11301783264886261,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRRLRRLR : EfficientHigh.check ruleR13RRRRLRRLR boxR13RRRRLRRLR = true := by decide +kernel

theorem areaR13RRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRRLR boxR13RRRRLRRLR).symm.trans geometryR13RRRRLRRLR) hit

theorem areaR13RRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRRL 3 hit with left | right
  · exact areaR13RRRRLRRLL p w left
  · exact areaR13RRRRLRRLR p w right

def boxR13RRRRLRRR : Box := [(65436699206263074,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-11301783264886261,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRRLRRRL : Box := [(65436699206263074,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18017991256084717),(-11301783264886261,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRRRLRRRLL : Box := [(65436699206263074,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18017991256084717),(-11301783264886261,-11032693187150874),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRRLRRRLL : EfficientHigh.check ruleR13RRRRLRRRLL boxR13RRRRLRRRLL = true := by decide +kernel

theorem areaR13RRRRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRRRLL boxR13RRRRLRRRLL).symm.trans geometryR13RRRRLRRRLL) hit

def boxR13RRRRLRRRLR : Box := [(65436699206263074,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,18017991256084717),(-11032693187150874,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRLRRRLR : EfficientHigh.check ruleR13RRRRLRRRLR boxR13RRRRLRRRLR = true := by decide +kernel

theorem areaR13RRRRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRRRLR boxR13RRRRLRRRLR).symm.trans geometryR13RRRRLRRRLR) hit

theorem areaR13RRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRRRL 4 hit with left | right
  · exact areaR13RRRRLRRRLL p w left
  · exact areaR13RRRRLRRRLR p w right

def boxR13RRRRLRRRR : Box := [(65436699206263074,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(18017991256084717,18357953355256127),(-11301783264886261,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRRLRRRR : EfficientHigh.check ruleR13RRRRLRRRR boxR13RRRRLRRRR = true := by decide +kernel

theorem areaR13RRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRRRR boxR13RRRRLRRRR).symm.trans geometryR13RRRRLRRRR) hit

theorem areaR13RRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRRR 3 hit with left | right
  · exact areaR13RRRRLRRRL p w left
  · exact areaR13RRRRLRRRR p w right

theorem areaR13RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRR 1 hit with left | right
  · exact areaR13RRRRLRRL p w left
  · exact areaR13RRRRLRRR p w right

theorem areaR13RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLR 4 hit with left | right
  · exact areaR13RRRRLRL p w left
  · exact areaR13RRRRLRR p w right

theorem areaR13RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRL 0 hit with left | right
  · exact areaR13RRRRLL p w left
  · exact areaR13RRRRLR p w right

def boxR13RRRRR : Box := [(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(18357953355256127,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRRR : EfficientHigh.check ruleR13RRRRR boxR13RRRRR = true := by decide +kernel

theorem areaR13RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRR boxR13RRRRR).symm.trans geometryR13RRRRR) hit

theorem areaR13RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRR 3 hit with left | right
  · exact areaR13RRRRL p w left
  · exact areaR13RRRRR p w right

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRR 6 hit with left | right
  · exact areaR13RRRL p w left
  · exact areaR13RRRR p w right

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 4 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (880,13286,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-11803727818043182,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (880,13690,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(-10179316181823603,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-7016389884933297),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (880,13944,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0880B010
