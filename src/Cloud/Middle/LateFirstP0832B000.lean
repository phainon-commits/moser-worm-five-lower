import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0832B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,1558808240879628),(-13454503886769358,-12916323731298583),(-7006663550890059,-5439393586742557),(-11451690442370885,-9842249491888625),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (832,312,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,1645481276716269),(-13992684042240132,-13454503886769358),(-6855391602574356,-5439393586742557),(-11793507889480782,-10071500006744352),(-2719696793371279,0),(-4305441243766195,-2342722806418245)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (832,312,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12336492845322006,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12336492845322006,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12336492845322006,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RL : Box := [(57772941641565597,58362461454234633),(346637649849393573,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12336492845322006,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12336492845322006,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (832,869,14,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RLL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-12916323731298583,-12378143575827809),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RLRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RLRL : EfficientHigh.check ruleR03RLRL boxR03RLRL = true := by decide +kernel

theorem areaR03RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRL boxR03RLRL).symm.trans geometryR03RLRL) hit

def boxR03RLRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RLRR : EfficientHigh.check ruleR03RLRR boxR03RLRR = true := by decide +kernel

theorem areaR03RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRR boxR03RLRR).symm.trans geometryR03RLRR) hit

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLR 6 hit with left | right
  · exact areaR03RLRL p w left
  · exact areaR03RLRR p w right

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RRLL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLL : EfficientHigh.check ruleR03RRLL boxR03RRLL = true := by decide +kernel

theorem areaR03RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLL boxR03RRLL).symm.trans geometryR03RRLL) hit

def boxR03RRLR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLR : EfficientHigh.check ruleR03RRLR boxR03RRLR = true := by decide +kernel

theorem areaR03RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLR boxR03RRLR).symm.trans geometryR03RRLR) hit

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRL 6 hit with left | right
  · exact areaR03RRLL p w left
  · exact areaR03RRLR p w right

def boxR03RRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (832,869,15,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-12847544037213440,-11142842947413040),(-5439393586742557,-2719696793371279),(-12916323731298583,-10305631703020209),(-2719696793371279,0),(-2152720621883098,-299725724128582)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) (.branch (1,1) .done .done) .done)))

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (832,869,16,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-10562971709183801),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (832,869,17,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-9358369777557012),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-9358369777557012),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-9358369777557012),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RL : Box := [(57772941641565597,58362461454234633),(353711887601422013,360786125353450453),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-9358369777557012),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-9358369777557012),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RRL : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-12916323731298583,-9358369777557012),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-9358369777557012),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨41991141360224768,[6, 2, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨30066452677703168,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (832,869,18,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-10763603109415486,-8691215175669631),(-2719696793371279,0),(-2152720621883098,-1614540466412324)]

def boxR07L : Box := [(58951981266903670,60131020892241743),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-10763603109415486,-8691215175669631),(-2719696793371279,0),(-2152720621883098,-1614540466412324)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨44346569113565440,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨27711024924362496,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(60131020892241743,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-10763603109415486,-8691215175669631),(-2719696793371279,0),(-2152720621883098,-1614540466412324)]

def boxR07RL : Box := [(60131020892241743,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-10763603109415486,-8691215175669631),(-2719696793371279,0),(-2152720621883098,-1883630544147711)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨44477514684833536,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨19234063280266752,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨8346016072827648,[5, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(60131020892241743,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-10763603109415486,-8691215175669631),(-2719696793371279,0),(-1883630544147711,-1614540466412324)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨44346569113565440,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨27711024924362496,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (832,875,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RL : Box := [(57772941641565597,58362461454234633),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-8610882487532389,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RRRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-6589436750755559),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRL : EfficientHigh.check ruleR08RRRL boxR08RRRL = true := by decide +kernel

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRL boxR08RRRL).symm.trans geometryR08RRRL) hit

def boxR08RRRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-6589436750755559,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RRRR : EfficientHigh.check ruleR08RRRR boxR08RRRR = true := by decide +kernel

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRR boxR08RRRR).symm.trans geometryR08RRRR) hit

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 6 hit with left | right
  · exact areaR08RRRL p w left
  · exact areaR08RRRR p w right

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (832,908,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨34071008753993216,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨37986585283934720,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (832,908,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RL : Box := [(57772941641565597,58362461454234633),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRL : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (832,908,11,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RL : Box := [(57772941641565597,58362461454234633),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit

def boxR11RRR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(0,2719696793371278),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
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

theorem source_R11 : stationaryView.lookup (832,908,12,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(57772941641565597,58362461454234633),(353711887601422013,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(58362461454234633,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6071840927885628),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (832,908,13,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(0,2719696793371278),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(0,2719696793371278),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨38109004668509952,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33948589369417984,[2, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (832,1689,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,7516377611530217),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-3059658892542689,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨7418435918074112,[2, 1, 8, 4, 0, 9]⟩,.terminal⟩,⟨⟨32424706131108352,[2, 1, 11, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨12889864373627648,[2, 1, 3, 4, 0, 9]⟩,.terminal⟩,⟨⟨12000587658812416,[0, 9, 6, 2, 1, 3, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7323999956305408,[9, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,1) (.branch (2,0) .done (.branch (2,3) (.branch (0,3) .done .done) .done)) .done) .done)

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : tailAdaptiveView.lookup (832,3105,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7727886568463799,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-5630261903558041),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (832,3125,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0832B000
