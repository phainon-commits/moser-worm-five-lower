import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11521856524565317,-10763603109415486),(-19037877553598949,-16318180760227671),(-17190025046042951,-14673804847003942),(-8839014578456656,-8159090380113836),(-6458161865649292,-4305441243766195)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 8, 0, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,2779,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-11127620780672529,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 0, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (768,2791,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10892042888484331,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9568909817544851),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-10892042888484331,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9568909817544851),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-10892042888484331,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9568909817544851),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨41699306458231808,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨30358287579696128,[9, 2, 1, 3, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done))

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit

def boxR02LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-10892042888484331,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9568909817544851),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨40600358026551808,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨31457236011376128,[9, 2, 1, 3, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,0) (.branch (0,1) .done (.branch (2,1) .done .done)) .done))

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 0 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-10892042888484331,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9568909817544851),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨41699306458231808,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨30358287579696128,[9, 2, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (768,2960,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10696585944080511,-8610882487532389),(-21757574346970227,-16318180760227671),(-17016831015893089,-12916323731298583),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10696585944080511,-8610882487532389),(-21757574346970227,-16318180760227671),(-17016831015893089,-12916323731298583),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨41699306458231808,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨30358287579696128,[9, 2, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10696585944080511,-8610882487532389),(-21757574346970227,-16318180760227671),(-17016831015893089,-12916323731298583),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨11194270466265344,[9, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨58780468230884352,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2082855340778240,[9, 6, 2, 1, 12]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,1) .done .done))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (768,2960,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11804740227239415,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11804740227239415,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨41699306458231808,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨30358287579696128,[9, 2, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11804740227239415,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11804740227239415,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8839014578456656),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨41699306458231808,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨30358287579696128,[9, 2, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11804740227239415,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-11804740227239415,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098)]

def boxR04RRLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-11804740227239415,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098)]

def boxR04RRLLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-11804740227239415,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8839014578456656,-8499052479285246),(-4305441243766195,-2152720621883098)]

def ruleR04RRLLL : FullHigh.Rule := .corner [⟨⟨41699306458231808,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨30358287579696128,[9, 2, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR04RRLLL : EfficientHigh.check ruleR04RRLLL boxR04RRLLL = true := by decide +kernel

theorem areaR04RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLL boxR04RRLLL).symm.trans geometryR04RRLLL) hit

def boxR04RRLLR : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-11804740227239415,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]

def boxR04RRLLRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-11804740227239415,-10207811357385902),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR04RRLLRL : FullHigh.Rule := .corner [⟨⟨41699306458231808,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨30358287579696128,[9, 2, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR04RRLLRL : EfficientHigh.check ruleR04RRLLRL boxR04RRLLRL = true := by decide +kernel

theorem areaR04RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRL boxR04RRLLRL).symm.trans geometryR04RRLLRL) hit

def boxR04RRLLRR : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-10207811357385902,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]

def boxR04RRLLRRL : Box := [(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-10207811357385902,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR04RRLLRRL : FullHigh.Rule := .corner [⟨⟨41699306458231808,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨30358287579696128,[9, 2, 1, 3, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,0) (.branch (2,1) .done .done) .done))

theorem geometryR04RRLLRRL : EfficientHigh.check ruleR04RRLLRRL boxR04RRLLRRL = true := by decide +kernel

theorem areaR04RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRRL boxR04RRLLRRL).symm.trans geometryR04RRLLRRL) hit

def boxR04RRLLRRR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-10207811357385902,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR04RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR04RRLLRRR : EfficientHigh.check ruleR04RRLLRRR boxR04RRLLRRR = true := by decide +kernel

theorem areaR04RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRRR boxR04RRLLRRR).symm.trans geometryR04RRLLRRR) hit

theorem areaR04RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRR 0 hit with left | right
  · exact areaR04RRLLRRL p w left
  · exact areaR04RRLLRRR p w right

theorem areaR04RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLR 4 hit with left | right
  · exact areaR04RRLLRL p w left
  · exact areaR04RRLLRR p w right

theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLL 7 hit with left | right
  · exact areaR04RRLLL p w left
  · exact areaR04RRLLR p w right

def boxR04RRLR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-11804740227239415,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR04RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLR : EfficientHigh.check ruleR04RRLR boxR04RRLR = true := by decide +kernel

theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLR boxR04RRLR).symm.trans geometryR04RRLR) hit

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 1 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right

def boxR04RRR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-11804740227239415,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨41699306458231808,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨30358287579696128,[9, 2, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (768,2960,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11481203071160999,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨55185283232460800,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨4330848727417344,[9, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨12541462078049792,[9, 6, 2, 1, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,1) .done .done))

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (768,2960,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6570666828372589,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4929646637303208),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,2993,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7929169369345585,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-3393924928977392),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (768,3097,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11530073252013462,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11530073252013462,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨7560871274337024,[9, 2, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38178502714164224,[9, 2, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26318220049426688,[9, 2, 1, 3, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11530073252013462,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11530073252013462,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-6119317785085377),(-6458161865649292,-4305441243766195)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨7560871274337024,[9, 2, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38178502714164224,[9, 2, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26318220049426688,[9, 2, 1, 3, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-11530073252013462,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR08RRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-2719696793371279,0),(-11530073252013462,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR08RRLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-2719696793371279,0),(-11530073252013462,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR08RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLL : EfficientHigh.check ruleR08RRLL boxR08RRLL = true := by decide +kernel

theorem areaR08RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLL boxR08RRLL).symm.trans geometryR08RRLL) hit

def boxR08RRLR : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-2719696793371279,0),(-11530073252013462,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR08RRLR : FullHigh.Rule := .corner [⟨⟨34089663745562368,[2, 1, 3, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨18718815058586624,[9, 2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨19249115233778944,[6, 2, 1, 8, 12, 0]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR08RRLR : EfficientHigh.check ruleR08RRLR boxR08RRLR = true := by decide +kernel

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLR boxR08RRLR).symm.trans geometryR08RRLR) hit

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 5 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-2719696793371279,0),(-11530073252013462,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨7560871274337024,[9, 2, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38178502714164224,[9, 2, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26318220049426688,[9, 2, 1, 3, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (768,3830,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨26430103545120768,[2, 10, 1, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨45627490492807168,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195)]

def boxR09RL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4843621399236970,-4574531321501583)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨26430103545120768,[2, 10, 1, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨45627490492807168,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4574531321501583,-4305441243766195)]

def boxR09RRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4574531321501583,-4305441243766195)]

def boxR09RRLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-4574531321501583,-4305441243766195)]

def ruleR09RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLL : EfficientHigh.check ruleR09RRLL boxR09RRLL = true := by decide +kernel

theorem areaR09RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLL boxR09RRLL).symm.trans geometryR09RRLL) hit

def boxR09RRLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-4574531321501583,-4305441243766195)]

def boxR09RRLRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,6189958033024885),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-4574531321501583,-4305441243766195)]

def ruleR09RRLRL : FullHigh.Rule := .corner [⟨⟨26430103545120768,[2, 10, 1, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨45627490492807168,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLRL : EfficientHigh.check ruleR09RRLRL boxR09RRLRL = true := by decide +kernel

theorem areaR09RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRL boxR09RRLRL).symm.trans geometryR09RRLRL) hit

def boxR09RRLRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(6189958033024885,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-4574531321501583,-4305441243766195)]

def boxR09RRLRRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(6189958033024885,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-4574531321501583,-4305441243766195)]

def boxR09RRLRRLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(6189958033024885,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-4574531321501583,-4305441243766195)]

def ruleR09RRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLRRLL : EfficientHigh.check ruleR09RRLRRLL boxR09RRLRRLL = true := by decide +kernel

theorem areaR09RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRRLL boxR09RRLRRLL).symm.trans geometryR09RRLRRLL) hit

def boxR09RRLRRLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(6189958033024885,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8341792409797002),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-4574531321501583,-4305441243766195)]

def ruleR09RRLRRLR : FullHigh.Rule := .corner [⟨⟨26430103545120768,[2, 10, 1, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨45627490492807168,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLRRLR : EfficientHigh.check ruleR09RRLRRLR boxR09RRLRRLR = true := by decide +kernel

theorem areaR09RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRRLR boxR09RRLRRLR).symm.trans geometryR09RRLRRLR) hit

theorem areaR09RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLRRL 0 hit with left | right
  · exact areaR09RRLRRLL p w left
  · exact areaR09RRLRRLR p w right

def boxR09RRLRRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(6189958033024885,7074237752028440),(-19037877553598949,-16318180760227671),(-8341792409797002,-8072702332061615),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-4574531321501583,-4305441243766195)]

def ruleR09RRLRRR : FullHigh.Rule := .corner [⟨⟨26430103545120768,[2, 10, 1, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨45627490492807168,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLRRR : EfficientHigh.check ruleR09RRLRRR boxR09RRLRRR = true := by decide +kernel

theorem areaR09RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRRR boxR09RRLRRR).symm.trans geometryR09RRLRRR) hit

theorem areaR09RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLRR 4 hit with left | right
  · exact areaR09RRLRRL p w left
  · exact areaR09RRLRRR p w right

theorem areaR09RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLR 2 hit with left | right
  · exact areaR09RRLRL p w left
  · exact areaR09RRLRR p w right

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRL 6 hit with left | right
  · exact areaR09RRLL p w left
  · exact areaR09RRLR p w right

def boxR09RRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4574531321501583,-4305441243766195)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨26430103545120768,[2, 10, 1, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨45627490492807168,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (768,3846,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-11094031133211749,-8610882487532389),(-21757574346970227,-16318180760227671),(-17132209635466619,-12916323731298583),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,4088,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(67205258644270184,68384298269608258),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12426471883573107,-11839963420357035),(-18689124923350871,-16318180760227671),(-12916323731298583,-10763603109415486),(-5779355685913967,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,6053,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-20037573988803694),(-11968197835282871,-11839963420357035),(-16950009847213897,-16318180760227671),(-11809578894679061,-11347852567058468),(-5986798555402067,-5439393586742557),(-4158858803670480,-2183252865628847)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 5, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (768,6156,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70152857707615368,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,11495636347046215),(-20397725950284588,-19037877553598949),(-7369678901014034,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-7610946460827466),(-6119317785085377,-5439393586742557),(-4305441243766195,-2829958963480145)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,6513,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-7616660628034674,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6840147097979691),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,6643,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,12379916066049770),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,12379916066049770),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6119317785085377,-5779355685913967),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨56531992033604864,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨15525602004323072,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,12379916066049770),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5779355685913967,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,11495636347046215),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5779355685913967,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(69563337894946331,70152857707615368),(343100530973379353,346637649849393573),(10611356628042660,11495636347046215),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5779355685913967,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨56531992033604864,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨15525602004323072,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit

def boxR15RLR : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,11495636347046215),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5779355685913967,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR15RLRL : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,11495636347046215),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5779355685913967,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR15RLRLL : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,11495636347046215),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5779355685913967,-5609374636328262),(-4305441243766195,-2152720621883098)]

def ruleR15RLRLL : FullHigh.Rule := .corner [⟨⟨56531992033604864,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨15525602004323072,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRLL : EfficientHigh.check ruleR15RLRLL boxR15RLRLL = true := by decide +kernel

theorem areaR15RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLL boxR15RLRLL).symm.trans geometryR15RLRLL) hit

def boxR15RLRLR : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,11495636347046215),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5609374636328262,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR15RLRLRL : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5609374636328262,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR15RLRLRLL : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5609374636328262,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR15RLRLRLLL : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5609374636328262,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR15RLRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLRLRLLL : EfficientHigh.check ruleR15RLRLRLLL boxR15RLRLRLLL = true := by decide +kernel

theorem areaR15RLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLRLLL boxR15RLRLRLLL).symm.trans geometryR15RLRLRLLL) hit

def boxR15RLRLRLLR : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-5609374636328262,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR15RLRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 5, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15RLRLRLLR : EfficientHigh.check ruleR15RLRLRLLR boxR15RLRLRLLR = true := by decide +kernel

theorem areaR15RLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLRLLR boxR15RLRLRLLR).symm.trans geometryR15RLRLRLLR) hit

theorem areaR15RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLRLL 6 hit with left | right
  · exact areaR15RLRLRLLL p w left
  · exact areaR15RLRLRLLR p w right

def boxR15RLRLRLR : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5609374636328262,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR15RLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRLRLR : EfficientHigh.check ruleR15RLRLRLR boxR15RLRLRLR = true := by decide +kernel

theorem areaR15RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLRLR boxR15RLRLRLR).symm.trans geometryR15RLRLRLR) hit

theorem areaR15RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLRL 4 hit with left | right
  · exact areaR15RLRLRLL p w left
  · exact areaR15RLRLRLR p w right

def boxR15RLRLRR : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(11053496487544437,11495636347046215),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5609374636328262,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR15RLRLRR : FullHigh.Rule := .corner [⟨⟨56531992033604864,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨15525602004323072,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRLRR : EfficientHigh.check ruleR15RLRLRR boxR15RLRLRR = true := by decide +kernel

theorem areaR15RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLRR boxR15RLRLRR).symm.trans geometryR15RLRLRR) hit

theorem areaR15RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLR 2 hit with left | right
  · exact areaR15RLRLRL p w left
  · exact areaR15RLRLRR p w right

theorem areaR15RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRL 7 hit with left | right
  · exact areaR15RLRLL p w left
  · exact areaR15RLRLR p w right

def boxR15RLRR : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,11495636347046215),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5779355685913967,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR15RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRR : EfficientHigh.check ruleR15RLRR boxR15RLRR = true := by decide +kernel

theorem areaR15RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRR boxR15RLRR).symm.trans geometryR15RLRR) hit

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLR 5 hit with left | right
  · exact areaR15RLRL p w left
  · exact areaR15RLRR p w right

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 0 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(11495636347046215,12379916066049770),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5779355685913967,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨56531992033604864,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨15525602004323072,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (768,6690,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B001
