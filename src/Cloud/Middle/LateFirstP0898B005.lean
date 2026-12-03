import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0898B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2302685445442951),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 10]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (898,3170,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1771869576082853),(-1359848396685640,0),(0,2152720621883097)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 4, 10]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (898,3174,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2123772204054299),(-1359848396685640,0),(0,2152720621883097)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 4, 10]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (898,3174,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,71921417145622478),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-5913116783194524,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2551404481055847)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 3, 8, 10]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (898,3312,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-505359362538378),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,3) .done .done))

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (898,3312,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1420651495254768),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨44270105919699200,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨27787488118228736,[1, 8, 10, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (898,3312,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-7004305105837197,-4305441243766195),(-5439393586742557,0),(0,3031955134542908)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 3, 10, 11]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (898,3312,12,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-7561048738684023,-4305441243766195),(-5439393586742557,0),(0,2534011219006972)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-7561048738684023,-4305441243766195),(-5439393586742557,0),(0,2534011219006972)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-7561048738684023,-4305441243766195),(-5439393586742557,0),(0,2534011219006972)]

def boxR07LLL : Box := [(70742377520284405,71921417145622478),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-7561048738684023,-4305441243766195),(-5439393586742557,0),(0,2534011219006972)]

def boxR07LLLL : Box := [(70742377520284405,71921417145622478),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-7561048738684023,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2534011219006972)]

def ruleR07LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 10, 11]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done (.branch (0,0) .done .done)))) .done))

theorem geometryR07LLLL : EfficientHigh.check ruleR07LLLL boxR07LLLL = true := by decide +kernel

theorem areaR07LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLL boxR07LLLL).symm.trans geometryR07LLLL) hit

def boxR07LLLR : Box := [(70742377520284405,71921417145622478),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-7561048738684023,-4305441243766195),(-2719696793371279,0),(0,2534011219006972)]

def ruleR07LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR07LLLR : EfficientHigh.check ruleR07LLLR boxR07LLLR = true := by decide +kernel

theorem areaR07LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLR boxR07LLLR).symm.trans geometryR07LLLR) hit

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLL 7 hit with left | right
  · exact areaR07LLLL p w left
  · exact areaR07LLLR p w right

def boxR07LLR : Box := [(71921417145622478,73100456770960552),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-7561048738684023,-4305441243766195),(-5439393586742557,0),(0,2534011219006972)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-7561048738684023,-4305441243766195),(-5439393586742557,0),(0,2534011219006972)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 0 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-2690900777353873,-2152720621883098),(-10878787173485114,-8159090380113836),(-7561048738684023,-4305441243766195),(-5439393586742557,0),(0,2534011219006972)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (898,3334,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1735453109207965),(-5439393586742557,0),(0,3757750927034295)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (898,3334,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-7329533453647683,-4305441243766195),(-5439393586742557,0),(0,3196461180579617)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-7329533453647683,-4305441243766195),(-5439393586742557,0),(0,3196461180579617)]

def boxR09LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-7329533453647683,-4305441243766195),(-5439393586742557,0),(0,3196461180579617)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 3, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-7329533453647683,-4305441243766195),(-5439393586742557,0),(0,3196461180579617)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-2690900777353873,-2152720621883098),(-2719696793371279,0),(-7329533453647683,-4305441243766195),(-5439393586742557,0),(0,3196461180579617)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (898,3334,10,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LRL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LRLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LRLLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LRLLLL : Box := [(66026219018932111,66615738831601147),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LRLLLLL : Box := [(66026219018932111,66615738831601147),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-4305441243766195,-2670991984697133),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 8, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LRLLLLL : EfficientHigh.check ruleR10LRLLLLL boxR10LRLLLLL = true := by decide +kernel

theorem areaR10LRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLLLL boxR10LRLLLLL).symm.trans geometryR10LRLLLLL) hit

def boxR10LRLLLLR : Box := [(66026219018932111,66615738831601147),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-2670991984697133,-1036542725628070),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LRLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLLLR : EfficientHigh.check ruleR10LRLLLLR boxR10LRLLLLR = true := by decide +kernel

theorem areaR10LRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLLLR boxR10LRLLLLR).symm.trans geometryR10LRLLLLR) hit

theorem areaR10LRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLLL 6 hit with left | right
  · exact areaR10LRLLLLL p w left
  · exact areaR10LRLLLLR p w right

def boxR10LRLLLR : Box := [(66615738831601147,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LRLLLR : EfficientHigh.check ruleR10LRLLLR boxR10LRLLLR = true := by decide +kernel

theorem areaR10LRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLLR boxR10LRLLLR).symm.trans geometryR10LRLLLR) hit

theorem areaR10LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLL 0 hit with left | right
  · exact areaR10LRLLLL p w left
  · exact areaR10LRLLLR p w right

def boxR10LRLLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-1883630544147711,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LRLLR : EfficientHigh.check ruleR10LRLLR boxR10LRLLR = true := by decide +kernel

theorem areaR10LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLR boxR10LRLLR).symm.trans geometryR10LRLLR) hit

theorem areaR10LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLL 4 hit with left | right
  · exact areaR10LRLLL p w left
  · exact areaR10LRLLR p w right

def boxR10LRLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10LRLRL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10LRLRLL : Box := [(66026219018932111,66615738831601147),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10LRLRLLL : Box := [(66026219018932111,66615738831601147),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-4305441243766195,-2670991984697133),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10LRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 3, 8, 10]⟩,(.rotate 2 .terminal)⟩] (.branch (2,1) (.branch (1,3) (.branch (1,0) .done (.branch (1,1) (.branch (2,3) .done .done) .done)) .done) .done)

theorem geometryR10LRLRLLL : EfficientHigh.check ruleR10LRLRLLL boxR10LRLRLLL = true := by decide +kernel

theorem areaR10LRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRLLL boxR10LRLRLLL).symm.trans geometryR10LRLRLLL) hit

def boxR10LRLRLLR : Box := [(66026219018932111,66615738831601147),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-2670991984697133,-1036542725628070),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10LRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 8, 5, 10, 11]⟩,(.cut 0 5 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LRLRLLR : EfficientHigh.check ruleR10LRLRLLR boxR10LRLRLLR = true := by decide +kernel

theorem areaR10LRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRLLR boxR10LRLRLLR).symm.trans geometryR10LRLRLLR) hit

theorem areaR10LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRLL 6 hit with left | right
  · exact areaR10LRLRLLL p w left
  · exact areaR10LRLRLLR p w right

def boxR10LRLRLR : Box := [(66615738831601147,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10LRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LRLRLR : EfficientHigh.check ruleR10LRLRLR boxR10LRLRLR = true := by decide +kernel

theorem areaR10LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRLR boxR10LRLRLR).symm.trans geometryR10LRLRLR) hit

theorem areaR10LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRL 0 hit with left | right
  · exact areaR10LRLRLL p w left
  · exact areaR10LRLRLR p w right

def boxR10LRLRR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-9178976677628066),(-1883630544147711,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LRLRR : EfficientHigh.check ruleR10LRLRR boxR10LRLRR = true := by decide +kernel

theorem areaR10LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRR boxR10LRLRR).symm.trans geometryR10LRLRR) hit

theorem areaR10LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLR 4 hit with left | right
  · exact areaR10LRLRL p w left
  · exact areaR10LRLRR p w right

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRL 8 hit with left | right
  · exact areaR10LRLL p w left
  · exact areaR10LRLR p w right

def boxR10LRR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9178976677628066,-8839014578456656),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LRRL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9178976677628066,-8839014578456656),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LRRLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9178976677628066,-8839014578456656),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LRRLL : FullHigh.Rule := .corner [⟨⟨24687051680803840,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨47370542357124096,[6, 2, 12, 1, 8, 4, 10, 0]⟩,.terminal⟩] .done

theorem geometryR10LRRLL : EfficientHigh.check ruleR10LRRLL boxR10LRRLL = true := by decide +kernel

theorem areaR10LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRLL boxR10LRRLL).symm.trans geometryR10LRRLL) hit

def boxR10LRRLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9178976677628066,-8839014578456656),(-1883630544147711,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LRRLR : EfficientHigh.check ruleR10LRRLR boxR10LRRLR = true := by decide +kernel

theorem areaR10LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRLR boxR10LRRLR).symm.trans geometryR10LRRLR) hit

theorem areaR10LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRL 4 hit with left | right
  · exact areaR10LRRLL p w left
  · exact areaR10LRRLR p w right

def boxR10LRRR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9178976677628066,-8839014578456656),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10LRRRL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9178976677628066,-8839014578456656),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10LRRRLL : Box := [(66026219018932111,66615738831601147),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9178976677628066,-8839014578456656),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10LRRRLLL : Box := [(66026219018932111,66615738831601147),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9178976677628066,-8839014578456656),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-4305441243766195,-2670991984697133),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10LRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 3, 8, 10]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10LRRRLLL : EfficientHigh.check ruleR10LRRRLLL boxR10LRRRLLL = true := by decide +kernel

theorem areaR10LRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRLLL boxR10LRRRLLL).symm.trans geometryR10LRRRLLL) hit

def boxR10LRRRLLR : Box := [(66026219018932111,66615738831601147),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9178976677628066,-8839014578456656),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-2670991984697133,-1036542725628070),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10LRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 8, 5, 10, 11]⟩,(.cut 0 5 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LRRRLLR : EfficientHigh.check ruleR10LRRRLLR boxR10LRRRLLR = true := by decide +kernel

theorem areaR10LRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRLLR boxR10LRRRLLR).symm.trans geometryR10LRRRLLR) hit

theorem areaR10LRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRRLL 6 hit with left | right
  · exact areaR10LRRRLLL p w left
  · exact areaR10LRRRLLR p w right

def boxR10LRRRLR : Box := [(66615738831601147,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9178976677628066,-8839014578456656),(-2152720621883098,-1883630544147711),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10LRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LRRRLR : EfficientHigh.check ruleR10LRRRLR boxR10LRRRLR = true := by decide +kernel

theorem areaR10LRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRLR boxR10LRRRLR).symm.trans geometryR10LRRRLR) hit

theorem areaR10LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRRL 0 hit with left | right
  · exact areaR10LRRRLL p w left
  · exact areaR10LRRRLR p w right

def boxR10LRRRR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9178976677628066,-8839014578456656),(-1883630544147711,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10LRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LRRRR : EfficientHigh.check ruleR10LRRRR boxR10LRRRR = true := by decide +kernel

theorem areaR10LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRR boxR10LRRRR).symm.trans geometryR10LRRRR) hit

theorem areaR10LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRR 4 hit with left | right
  · exact areaR10LRRRL p w left
  · exact areaR10LRRRR p w right

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRR 8 hit with left | right
  · exact areaR10LRRL p w left
  · exact areaR10LRRR p w right

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-5439393586742557,0),(0,4305441243766194)]

def boxR10RL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8839014578456656,-8499052479285246),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-5439393586742557,0),(0,4305441243766194)]

def boxR10RLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8839014578456656,-8499052479285246),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (2,1) .done .done) .done) .done)

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit

def boxR10RLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8839014578456656,-8499052479285246),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨30024586150330112,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨34239093500665088,[6, 2, 1, 8, 4, 10, 0]⟩,.terminal⟩,⟨⟨7793914386932736,[0, 6, 2, 12, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8499052479285246,-8159090380113836),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (898,3387,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,-909528245769295),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-4305441243766195,-909528245769295),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-4305441243766195,-909528245769295),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LLL : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-4305441243766195,-909528245769295),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LLLL : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-16318180760227671,-13598483966856393),(-4305441243766195,-909528245769295),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (1,3) (.branch (2,0) .done .done) .done)) .done))

theorem geometryR11LLLL : EfficientHigh.check ruleR11LLLL boxR11LLLL = true := by decide +kernel

theorem areaR11LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLLL boxR11LLLL).symm.trans geometryR11LLLL) hit

def boxR11LLLR : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-909528245769295),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LLLRL : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-909528245769295),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LLLRLL : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-909528245769295),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11LLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LLLRLL : EfficientHigh.check ruleR11LLLRLL boxR11LLLRLL = true := by decide +kernel

theorem areaR11LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLLRLL boxR11LLLRLL).symm.trans geometryR11LLLRLL) hit

def boxR11LLLRLR : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-909528245769295),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11LLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done))

theorem geometryR11LLLRLR : EfficientHigh.check ruleR11LLLRLR boxR11LLLRLR = true := by decide +kernel

theorem areaR11LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLLRLR boxR11LLLRLR).symm.trans geometryR11LLLRLR) hit

theorem areaR11LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LLLRL 7 hit with left | right
  · exact areaR11LLLRLL p w left
  · exact areaR11LLLRLR p w right

def boxR11LLLRR : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-909528245769295),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR11LLLRR : EfficientHigh.check ruleR11LLLRR boxR11LLLRR = true := by decide +kernel

theorem areaR11LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLLRR boxR11LLLRR).symm.trans geometryR11LLLRR) hit

theorem areaR11LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LLLR 3 hit with left | right
  · exact areaR11LLLRL p w left
  · exact areaR11LLLRR p w right

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LLL 5 hit with left | right
  · exact areaR11LLLL p w left
  · exact areaR11LLLR p w right

def boxR11LLR : Box := [(67205258644270184,68384298269608258),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-4305441243766195,-909528245769295),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 0 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-4305441243766195,-909528245769295),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 0 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-1614540466412324,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,-909528245769295),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (898,3387,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2541918819376693),(-10287833477292842,-5439393586742557),(0,4305441243766194)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (898,3390,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-1313204255056992),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,-1313204255056992),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,-1313204255056992),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LLL : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,-1313204255056992),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LLLL : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-1313204255056992),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LLLLL : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-1313204255056992),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LLLLLL : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-1313204255056992),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13LLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LLLLLL : EfficientHigh.check ruleR13LLLLLL boxR13LLLLLL = true := by decide +kernel

theorem areaR13LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLLLL boxR13LLLLLL).symm.trans geometryR13LLLLLL) hit

def boxR13LLLLLR : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-1313204255056992),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13LLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LLLLLR : EfficientHigh.check ruleR13LLLLLR boxR13LLLLLR = true := by decide +kernel

theorem areaR13LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLLLR boxR13LLLLLR).symm.trans geometryR13LLLLLR) hit

theorem areaR13LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLLLL 7 hit with left | right
  · exact areaR13LLLLLL p w left
  · exact areaR13LLLLLR p w right

def boxR13LLLLR : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-1313204255056992),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 10, 11]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13LLLLR : EfficientHigh.check ruleR13LLLLR boxR13LLLLR = true := by decide +kernel

theorem areaR13LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLLR boxR13LLLLR).symm.trans geometryR13LLLLR) hit

theorem areaR13LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLLL 3 hit with left | right
  · exact areaR13LLLLL p w left
  · exact areaR13LLLLR p w right

def boxR13LLLR : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-1313204255056992),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR13LLLR : EfficientHigh.check ruleR13LLLR boxR13LLLR = true := by decide +kernel

theorem areaR13LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLR boxR13LLLR).symm.trans geometryR13LLLR) hit

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLL 5 hit with left | right
  · exact areaR13LLLL p w left
  · exact areaR13LLLR p w right

def boxR13LLR : Box := [(67205258644270184,68384298269608258),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,-1313204255056992),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 0 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,-1313204255056992),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 0 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-1614540466412324,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-1313204255056992),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (898,3390,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR14LL : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 8, 4, 11]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit

def boxR14LR : Box := [(68384298269608258,70742377520284405),(353711887601422013,360786125353450453),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 0 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-1614540466412324,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (898,3390,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR15L : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR15RL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def boxR15RLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit

def boxR15RLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def boxR15RLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def boxR15RLRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,217532810874874538),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def ruleR15RLRLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRLL : EfficientHigh.check ruleR15RLRLL boxR15RLRLL = true := by decide +kernel

theorem areaR15RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLL boxR15RLRLL).symm.trans geometryR15RLRLL) hit

def boxR15RLRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def boxR15RLRLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def boxR15RLRLRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def ruleR15RLRLRLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRLRLL : EfficientHigh.check ruleR15RLRLRLL boxR15RLRLRLL = true := by decide +kernel

theorem areaR15RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLRLL boxR15RLRLRLL).symm.trans geometryR15RLRLRLL) hit

def boxR15RLRLRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def boxR15RLRLRLRL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def ruleR15RLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR15RLRLRLRL : EfficientHigh.check ruleR15RLRLRLRL boxR15RLRLRLRL = true := by decide +kernel

theorem areaR15RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLRLRL boxR15RLRLRLRL).symm.trans geometryR15RLRLRLRL) hit

def boxR15RLRLRLRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def ruleR15RLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 3, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLRLRLRR : EfficientHigh.check ruleR15RLRLRLRR boxR15RLRLRLRR = true := by decide +kernel

theorem areaR15RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLRLRR boxR15RLRLRLRR).symm.trans geometryR15RLRLRLRR) hit

theorem areaR15RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLRLR 0 hit with left | right
  · exact areaR15RLRLRLRL p w left
  · exact areaR15RLRLRLRR p w right

theorem areaR15RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLRL 4 hit with left | right
  · exact areaR15RLRLRLL p w left
  · exact areaR15RLRLRLR p w right

def boxR15RLRLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4843621399236968,5381801554707742)]

def ruleR15RLRLRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRLRR : EfficientHigh.check ruleR15RLRLRR boxR15RLRLRR = true := by decide +kernel

theorem areaR15RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLRR boxR15RLRLRR).symm.trans geometryR15RLRLRR) hit

theorem areaR15RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLR 8 hit with left | right
  · exact areaR15RLRLRL p w left
  · exact areaR15RLRLRR p w right

theorem areaR15RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRL 2 hit with left | right
  · exact areaR15RLRLL p w left
  · exact areaR15RLRLR p w right

def boxR15RLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def boxR15RLRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,217532810874874538),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def ruleR15RLRRL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRRL : EfficientHigh.check ruleR15RLRRL boxR15RLRRL = true := by decide +kernel

theorem areaR15RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRL boxR15RLRRL).symm.trans geometryR15RLRRL) hit

def boxR15RLRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def boxR15RLRRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def boxR15RLRRRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-16318180760227671,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def ruleR15RLRRRLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRRRLL : EfficientHigh.check ruleR15RLRRRLL boxR15RLRRRLL = true := by decide +kernel

theorem areaR15RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRRLL boxR15RLRRRLL).symm.trans geometryR15RLRRRLL) hit

def boxR15RLRRRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-16318180760227671,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def boxR15RLRRRLRL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-16318180760227671,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def ruleR15RLRRRLRL : FullHigh.Rule := .corner [⟨⟨53359808838572544,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRRRLRL : EfficientHigh.check ruleR15RLRRRLRL boxR15RLRRRLRL = true := by decide +kernel

theorem areaR15RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRRLRL boxR15RLRRRLRL).symm.trans geometryR15RLRRRLRL) hit

def boxR15RLRRRLRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-16318180760227671,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def ruleR15RLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR15RLRRRLRR : EfficientHigh.check ruleR15RLRRRLRR boxR15RLRRRLRR = true := by decide +kernel

theorem areaR15RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRRLRR boxR15RLRRRLRR).symm.trans geometryR15RLRRRLRR) hit

theorem areaR15RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRRLR 0 hit with left | right
  · exact areaR15RLRRRLRL p w left
  · exact areaR15RLRRRLRR p w right

theorem areaR15RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRRL 4 hit with left | right
  · exact areaR15RLRRRLL p w left
  · exact areaR15RLRRRLR p w right

def boxR15RLRRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4843621399236968,5381801554707742)]

def ruleR15RLRRRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRRRR : EfficientHigh.check ruleR15RLRRRR boxR15RLRRRR = true := by decide +kernel

theorem areaR15RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRRR boxR15RLRRRR).symm.trans geometryR15RLRRRR) hit

theorem areaR15RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRR 8 hit with left | right
  · exact areaR15RLRRRL p w left
  · exact areaR15RLRRRR p w right

theorem areaR15RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRR 2 hit with left | right
  · exact areaR15RLRRL p w left
  · exact areaR15RLRRR p w right

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLR 5 hit with left | right
  · exact areaR15RLRL p w left
  · exact areaR15RLRR p w right

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 4 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(5381801554707742,6458161865649291)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (898,3457,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0898B005
