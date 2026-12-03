import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0016B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(0,339962099171409),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(62489100142917890,63078619955586927),(28296951008113761,31834069884127981),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(0,339962099171409),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨56517491595767040,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨11558312242749952,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨3981790199410944,[0, 2, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(63078619955586927,63668139768255964),(28296951008113761,31834069884127981),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(0,339962099171409),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(63078619955586927,63668139768255964),(28296951008113761,31834069884127981),(7074237752028440,8842797190035550),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(0,339962099171409),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(63078619955586927,63668139768255964),(28296951008113761,31834069884127981),(7074237752028440,8842797190035550),(-12238635570170754,-11558711371827934),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(0,339962099171409),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨56517491595767040,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨11558312242749952,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨3981790199410944,[0, 2, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(63078619955586927,63668139768255964),(28296951008113761,31834069884127981),(7074237752028440,8842797190035550),(-11558711371827934,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(0,339962099171409),(-4305441243766195,-2152720621883098)]

def boxR00RLRL : Box := [(63078619955586927,63668139768255964),(28296951008113761,31834069884127981),(7074237752028440,8842797190035550),(-11558711371827934,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-9518938776799475),(-15069044353181680,-12916323731298583),(0,339962099171409),(-4305441243766195,-2152720621883098)]

def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := by decide +kernel

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit

def boxR00RLRR : Box := [(63078619955586927,63668139768255964),(28296951008113761,31834069884127981),(7074237752028440,8842797190035550),(-11558711371827934,-10878787173485114),(-12916323731298583,-10763603109415486),(-9518938776799475,-8159090380113836),(-15069044353181680,-12916323731298583),(0,339962099171409),(-4305441243766195,-2152720621883098)]

def boxR00RLRRL : Box := [(63078619955586927,63668139768255964),(28296951008113761,31834069884127981),(7074237752028440,8842797190035550),(-11558711371827934,-10878787173485114),(-12916323731298583,-10763603109415486),(-9518938776799475,-8159090380113836),(-15069044353181680,-12916323731298583),(0,169981049585704),(-4305441243766195,-2152720621883098)]

def boxR00RLRRLL : Box := [(63078619955586927,63668139768255964),(28296951008113761,31834069884127981),(7074237752028440,7958517471031995),(-11558711371827934,-10878787173485114),(-12916323731298583,-10763603109415486),(-9518938776799475,-8159090380113836),(-15069044353181680,-12916323731298583),(0,169981049585704),(-4305441243766195,-2152720621883098)]

def ruleR00RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRLL : EfficientHigh.check ruleR00RLRRLL boxR00RLRRLL = true := by decide +kernel

theorem areaR00RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLL boxR00RLRRLL).symm.trans geometryR00RLRRLL) hit

def boxR00RLRRLR : Box := [(63078619955586927,63668139768255964),(28296951008113761,31834069884127981),(7958517471031995,8842797190035550),(-11558711371827934,-10878787173485114),(-12916323731298583,-10763603109415486),(-9518938776799475,-8159090380113836),(-15069044353181680,-12916323731298583),(0,169981049585704),(-4305441243766195,-2152720621883098)]

def ruleR00RLRRLR : FullHigh.Rule := .corner [⟨⟨56517491595767040,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨11558312242749952,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨3981790199410944,[0, 2, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00RLRRLR : EfficientHigh.check ruleR00RLRRLR boxR00RLRRLR = true := by decide +kernel

theorem areaR00RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLR boxR00RLRRLR).symm.trans geometryR00RLRRLR) hit

theorem areaR00RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRL 2 hit with left | right
  · exact areaR00RLRRLL p w left
  · exact areaR00RLRRLR p w right

def boxR00RLRRR : Box := [(63078619955586927,63668139768255964),(28296951008113761,31834069884127981),(7074237752028440,8842797190035550),(-11558711371827934,-10878787173485114),(-12916323731298583,-10763603109415486),(-9518938776799475,-8159090380113836),(-15069044353181680,-12916323731298583),(169981049585704,339962099171409),(-4305441243766195,-2152720621883098)]

def ruleR00RLRRR : FullHigh.Rule := .corner [⟨⟨56517491595767040,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨11558312242749952,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨3981790199410944,[0, 2, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00RLRRR : EfficientHigh.check ruleR00RLRRR boxR00RLRRR = true := by decide +kernel

theorem areaR00RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRR boxR00RLRRR).symm.trans geometryR00RLRRR) hit

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRR 7 hit with left | right
  · exact areaR00RLRRL p w left
  · exact areaR00RLRRR p w right

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 5 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(63078619955586927,63668139768255964),(28296951008113761,31834069884127981),(8842797190035550,10611356628042660),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(0,339962099171409),(-4305441243766195,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨56517491595767040,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨11558312242749952,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨3981790199410944,[0, 2, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (16,627,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-15069044353181680,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-15069044353181680,-12916323731298583),(0,679924198342819),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(61310060517579817,62489100142917890),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-15069044353181680,-12916323731298583),(0,679924198342819),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨56517491595767040,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨11558312242749952,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨3981790199410944,[0, 2, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit

def boxR01LR : Box := [(62489100142917890,63668139768255964),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-15069044353181680,-12916323731298583),(0,679924198342819),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 10, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-15069044353181680,-12916323731298583),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨56517491595767040,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨11558312242749952,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨3981790199410944,[0, 2, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (16,627,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4617975205235018),(-21757574346970227,-16318180760227671),(-13620967017060136,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-540258296482828)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4617975205235018),(-21757574346970227,-16318180760227671),(-13620967017060136,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-540258296482828)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨10196860503149824,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨61860733534778112,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(73100456770960552,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4617975205235018),(-21757574346970227,-16318180760227671),(-13620967017060136,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-540258296482828)]

def boxR02RL : Box := [(73100456770960552,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4617975205235018),(-21757574346970227,-16318180760227671),(-13620967017060136,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2422849770124512)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(73100456770960552,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4617975205235018),(-21757574346970227,-16318180760227671),(-13620967017060136,-12916323731298583),(1359848396685639,2719696793371278),(-2422849770124512,-540258296482828)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨10196860503149824,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨61860733534778112,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (16,1113,2,0) = some boxR02 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0016B000
