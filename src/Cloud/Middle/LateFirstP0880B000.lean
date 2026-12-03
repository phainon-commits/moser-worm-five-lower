import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0880B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨16474211054458112,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨19554585964505600,[0, 2, 11, 1, 4]⟩,.terminal⟩,⟨⟨36028797018964224,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (880,60,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-14191254595282330,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨4322371576172544,[9, 2, 3, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21266666945796864,[10, 11, 1, 4, 0, 9, 2]⟩,(.cut 3 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36170815031052544,[10, 1, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10297740484905984,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (880,64,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-15168777827937695,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨4322371576172544,[9, 2, 3, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21266666945796864,[10, 11, 1, 4, 0, 9, 2]⟩,(.cut 3 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36170815031052544,[10, 1, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10297740484905984,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (880,64,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-15097007743699979,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨4322371576172544,[9, 2, 3, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21266666945796864,[10, 11, 1, 4, 0, 9, 2]⟩,(.cut 3 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36170815031052544,[10, 1, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10297740484905984,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (880,64,6,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-13185413809033971,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-13185413809033971,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨54045682328303616,[0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18011911709624320,[0, 6, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-13185413809033971,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (880,505,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(13598483966856391,16318180760227669),(-10663256424534208,-8610882487532389),(16318180760227669,19037877553598947),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (0,3) .done (.branch (2,3) (.branch (2,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)) .done))

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (880,505,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(2652839157010665,3537118876014220),(1359848396685639,2719696793371278),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(2652839157010665,3094979016512442),(1359848396685639,2719696793371278),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3094979016512442,3537118876014220),(1359848396685639,2719696793371278),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR06RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3094979016512442,3537118876014220),(1359848396685639,2719696793371278),(-11032693187150874,-10898148148283180),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3094979016512442,3537118876014220),(1359848396685639,2719696793371278),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR06RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3094979016512442,3537118876014220),(1359848396685639,2039772595028458),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3094979016512442,3537118876014220),(2039772595028458,2719696793371278),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR06RRRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3094979016512442,3537118876014220),(2039772595028458,2719696793371278),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3094979016512442,3537118876014220),(2039772595028458,2719696793371278),(-10898148148283180,-10763603109415486),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := by decide +kernel

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 6 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (880,526,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(1768559438007110,3537118876014220),(1651875667611194,2719696793371278),(-11227532237685818,-10763603109415486),(4079545190056917,5400811068590889),(-12090775008500791,-10763603109415486),(2719696793371278,4098512009815596),(-6206146195109162,-4305441243766195)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (880,533,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(1768559438007110,3537118876014220),(1421916826606074,2719696793371278),(-11305889827170482,-10763603109415486),(4079545190056917,5216136822558905),(-12341317101242845,-10763603109415486),(2719696793371278,4582218065345578),(-6458161865649292,-4305441243766195)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (880,533,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-6726855266329500,-6458161865649292),(836255040119947,2719696793371278),(-8610882487532389,-7438166041267382),(2719696793371278,4949156230888978),(-6063779124264666,-4305441243766195)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨55060388619099136,[4, 0, 9, 2, 10, 11, 1]⟩,.terminal⟩,⟨⟨16997205418828800,[0, 2, 10, 11, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (880,1129,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-7866714890865092,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-5278794503454584),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 11, 1]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (880,1279,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-5381801554707744,-4305441243766195)]

def boxR11L : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195)]

def boxR11RL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,4419507289228326),(-4843621399236970,-4305441243766195)]

def boxR11RLL : Box := [(67205258644270184,67794778456939221),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,4419507289228326),(-4843621399236970,-4305441243766195)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit

def boxR11RLR : Box := [(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,4419507289228326),(-4843621399236970,-4305441243766195)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 0 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(4419507289228326,4759469388399736),(-4843621399236970,-4305441243766195)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (880,1375,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-5010079485496164),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (880,1989,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,1768559438007110),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,1768559438007110),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1, 3]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,1768559438007110),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744)]

def boxR13RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,1768559438007110),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1, 3]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,1768559438007110),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5650891632443131,-5381801554707744)]

def boxR13RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,884279719003555),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5650891632443131,-5381801554707744)]

def boxR13RRLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,884279719003555),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5650891632443131,-5381801554707744)]

def ruleR13RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 11, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR13RRLL : EfficientHigh.check ruleR13RRLL boxR13RRLL = true := by decide +kernel

theorem areaR13RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLL boxR13RRLL).symm.trans geometryR13RRLL) hit

def boxR13RRLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,884279719003555),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5650891632443131,-5381801554707744)]

def ruleR13RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLR : EfficientHigh.check ruleR13RRLR boxR13RRLR = true := by decide +kernel

theorem areaR13RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLR boxR13RRLR).symm.trans geometryR13RRLR) hit

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRL 5 hit with left | right
  · exact areaR13RRLL p w left
  · exact areaR13RRLR p w right

def boxR13RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(884279719003555,1768559438007110),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5650891632443131,-5381801554707744)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1, 3]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (880,3658,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-12343834073002590,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (880,5759,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-12378143575827809,-11839963420357035),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-12378143575827809,-11839963420357035),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4843621399236970,-4574531321501583)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-12378143575827809,-11839963420357035),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4574531321501583,-4305441243766195)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-12378143575827809,-12109053498092422),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4574531321501583,-4305441243766195)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-12109053498092422,-11839963420357035),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4574531321501583,-4305441243766195)]

def boxR15RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-12109053498092422,-11839963420357035),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4574531321501583,-4305441243766195)]

def boxR15RRLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-12109053498092422,-11839963420357035),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4574531321501583,-4305441243766195)]

def ruleR15RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRLL : EfficientHigh.check ruleR15RRLL boxR15RRLL = true := by decide +kernel

theorem areaR15RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLL boxR15RRLL).symm.trans geometryR15RRLL) hit

def boxR15RRLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-12109053498092422,-11839963420357035),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4574531321501583,-4305441243766195)]

def boxR15RRLRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-12109053498092422,-11839963420357035),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4574531321501583,-4439986282633889)]

def ruleR15RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15RRLRL : EfficientHigh.check ruleR15RRLRL boxR15RRLRL = true := by decide +kernel

theorem areaR15RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLRL boxR15RRLRL).symm.trans geometryR15RRLRL) hit

def boxR15RRLRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-12109053498092422,-11839963420357035),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4439986282633889,-4305441243766195)]

def boxR15RRLRRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,7516377611530217),(16318180760227669,17678029156913308),(-12109053498092422,-11839963420357035),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4439986282633889,-4305441243766195)]

def boxR15RRLRRLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,7516377611530217),(16318180760227669,17678029156913308),(-12109053498092422,-11839963420357035),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4439986282633889,-4305441243766195)]

def ruleR15RRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRLRRLL : EfficientHigh.check ruleR15RRLRRLL boxR15RRLRRLL = true := by decide +kernel

theorem areaR15RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLRRLL boxR15RRLRRLL).symm.trans geometryR15RRLRRLL) hit

def boxR15RRLRRLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,7516377611530217),(16318180760227669,17678029156913308),(-12109053498092422,-11839963420357035),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4439986282633889,-4305441243766195)]

def ruleR15RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15RRLRRLR : EfficientHigh.check ruleR15RRLRRLR boxR15RRLRRLR = true := by decide +kernel

theorem areaR15RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLRRLR boxR15RRLRRLR).symm.trans geometryR15RRLRRLR) hit

theorem areaR15RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLRRL 0 hit with left | right
  · exact areaR15RRLRRLL p w left
  · exact areaR15RRLRRLR p w right

def boxR15RRLRRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7516377611530217,7958517471031995),(16318180760227669,17678029156913308),(-12109053498092422,-11839963420357035),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4439986282633889,-4305441243766195)]

def ruleR15RRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15RRLRRR : EfficientHigh.check ruleR15RRLRRR boxR15RRLRRR = true := by decide +kernel

theorem areaR15RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLRRR boxR15RRLRRR).symm.trans geometryR15RRLRRR) hit

theorem areaR15RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLRR 2 hit with left | right
  · exact areaR15RRLRRL p w left
  · exact areaR15RRLRRR p w right

theorem areaR15RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLR 8 hit with left | right
  · exact areaR15RRLRL p w left
  · exact areaR15RRLRR p w right

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRL 5 hit with left | right
  · exact areaR15RRLL p w left
  · exact areaR15RRLR p w right

def boxR15RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7958517471031995,8842797190035550),(16318180760227669,17678029156913308),(-12109053498092422,-11839963420357035),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4574531321501583,-4305441243766195)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (880,6366,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0880B000
