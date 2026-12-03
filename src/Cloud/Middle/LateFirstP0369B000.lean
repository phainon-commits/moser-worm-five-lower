import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0369B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨40714603949957632,[6, 0, 7, 2, 8, 1]⟩,.terminal⟩,⟨⟨7717838226786048,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨23625151861184256,[0, 8, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (369,132,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨43663425944706816,[6, 0, 7, 2, 8, 1]⟩,.terminal⟩,⟨⟨695248559259648,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨22941818281350144,[0, 8, 1, 3, 6]⟩,.terminal⟩,⟨⟨4757101252611328,[8, 1, 11, 6, 4, 0, 9]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (369,132,8,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8813308121855616),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (369,132,10,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9212160595798414),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨37185588324189440,[6, 0, 2, 8, 1, 11]⟩,.terminal⟩,⟨⟨34872005713738496,[0, 8, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (369,132,13,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-7367152561767064,-6458161865649292),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 6]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (369,174,9,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨41969610255543296,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21790552720718848,[2, 1, 3, 6, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8297431061665792,[4, 0, 7, 8, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RLL : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨41969610255543296,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21790552720718848,[2, 1, 3, 6, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8297431061665792,[4, 0, 7, 8, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit

def boxR05RLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10538825074313703,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RLRL : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10538825074313703,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR05RLRLL : Box := [(61310060517579817,66026219018932111),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(10538825074313703,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR05RLRLLL : Box := [(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(10538825074313703,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR05RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRLLL : EfficientHigh.check ruleR05RLRLLL boxR05RLRLLL = true := by decide +kernel

theorem areaR05RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLL boxR05RLRLLL).symm.trans geometryR05RLRLLL) hit

def boxR05RLRLLR : Box := [(63668139768255964,66026219018932111),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(10538825074313703,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR05RLRLLR : FullHigh.Rule := .corner [⟨⟨41969610255543296,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21790552720718848,[2, 1, 3, 6, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8297431061665792,[4, 0, 7, 8, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (0,0) .done (.branch (1,0) .done .done)) .done)

theorem geometryR05RLRLLR : EfficientHigh.check ruleR05RLRLLR boxR05RLRLLR = true := by decide +kernel

theorem areaR05RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLR boxR05RLRLLR).symm.trans geometryR05RLRLLR) hit

theorem areaR05RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRLL 0 hit with left | right
  · exact areaR05RLRLLL p w left
  · exact areaR05RLRLLR p w right

def boxR05RLRLR : Box := [(61310060517579817,66026219018932111),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(10538825074313703,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR05RLRLR : FullHigh.Rule := .corner [⟨⟨41969610255543296,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21790552720718848,[2, 1, 3, 6, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8297431061665792,[4, 0, 7, 8, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRLR : EfficientHigh.check ruleR05RLRLR boxR05RLRLR = true := by decide +kernel

theorem areaR05RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLR boxR05RLRLR).symm.trans geometryR05RLRLR) hit

theorem areaR05RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRL 1 hit with left | right
  · exact areaR05RLRLL p w left
  · exact areaR05RLRLR p w right

def boxR05RLRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(10538825074313703,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR05RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RLRR : EfficientHigh.check ruleR05RLRR boxR05RLRR = true := by decide +kernel

theorem areaR05RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRR boxR05RLRR).symm.trans geometryR05RLRR) hit

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLR 7 hit with left | right
  · exact areaR05RLRL p w left
  · exact areaR05RLRR p w right

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨41969610255543296,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21790552720718848,[2, 1, 3, 6, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8297431061665792,[4, 0, 7, 8, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (369,196,12,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,57772941641565597),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(57772941641565597,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(57772941641565597,58362461454234633),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(58362461454234633,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR06RRL : Box := [(58362461454234633,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR06RRLL : Box := [(58362461454234633,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06RRLLL : Box := [(58362461454234633,58657221360569151),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRLLL : EfficientHigh.check ruleR06RRLLL boxR06RRLLL = true := by decide +kernel

theorem areaR06RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLL boxR06RRLLL).symm.trans geometryR06RRLLL) hit

def boxR06RRLLR : Box := [(58657221360569151,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06RRLLRL : Box := [(58657221360569151,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLRL : EfficientHigh.check ruleR06RRLLRL boxR06RRLLRL = true := by decide +kernel

theorem areaR06RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRL boxR06RRLLRL).symm.trans geometryR06RRLLRL) hit

def boxR06RRLLRR : Box := [(58657221360569151,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5112711476972357,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06RRLLRRL : Box := [(58657221360569151,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5112711476972357,-4978166438104664),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06RRLLRRLL : Box := [(58657221360569151,58951981266903670),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5112711476972357,-4978166438104664),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLRRLL : EfficientHigh.check ruleR06RRLLRRLL boxR06RRLLRRLL = true := by decide +kernel

theorem areaR06RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRLL boxR06RRLLRRLL).symm.trans geometryR06RRLLRRLL) hit

def boxR06RRLLRRLR : Box := [(58657221360569151,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5112711476972357,-4978166438104664),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06RRLLRRLRL : Box := [(58657221360569151,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(8159090380113834,9518938776799473),(-5112711476972357,-4978166438104664),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RRLLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLRRLRL : EfficientHigh.check ruleR06RRLLRRLRL boxR06RRLLRRLRL = true := by decide +kernel

theorem areaR06RRLLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRLRL boxR06RRLLRRLRL).symm.trans geometryR06RRLLRRLRL) hit

def boxR06RRLLRRLRR : Box := [(58657221360569151,58951981266903670),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(-5112711476972357,-4978166438104664),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RRLLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLRRLRR : EfficientHigh.check ruleR06RRLLRRLRR boxR06RRLLRRLRR = true := by decide +kernel

theorem areaR06RRLLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRLRR boxR06RRLLRRLRR).symm.trans geometryR06RRLLRRLRR) hit

theorem areaR06RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRRLR 2 hit with left | right
  · exact areaR06RRLLRRLRL p w left
  · exact areaR06RRLLRRLRR p w right

theorem areaR06RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRRL 1 hit with left | right
  · exact areaR06RRLLRRLL p w left
  · exact areaR06RRLLRRLR p w right

def boxR06RRLLRRR : Box := [(58657221360569151,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4978166438104664,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06RRLLRRRL : Box := [(58657221360569151,58951981266903670),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4978166438104664,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06RRLLRRRLL : Box := [(58657221360569151,58951981266903670),(205152894808824767,206921454246831877),(3537118876014220,5305678314021330),(8159090380113834,9518938776799473),(-4978166438104664,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RRLLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLRRRLL : EfficientHigh.check ruleR06RRLLRRRLL boxR06RRLLRRRLL = true := by decide +kernel

theorem areaR06RRLLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRRLL boxR06RRLLRRRLL).symm.trans geometryR06RRLLRRRLL) hit

def boxR06RRLLRRRLR : Box := [(58657221360569151,58951981266903670),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(-4978166438104664,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RRLLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06RRLLRRRLR : EfficientHigh.check ruleR06RRLLRRRLR boxR06RRLLRRRLR = true := by decide +kernel

theorem areaR06RRLLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRRLR boxR06RRLLRRRLR).symm.trans geometryR06RRLLRRRLR) hit

theorem areaR06RRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRRRL 2 hit with left | right
  · exact areaR06RRLLRRRLL p w left
  · exact areaR06RRLLRRRLR p w right

def boxR06RRLLRRRR : Box := [(58657221360569151,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4978166438104664,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06RRLLRRRRL : Box := [(58657221360569151,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(8159090380113834,9518938776799473),(-4978166438104664,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RRLLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLRRRRL : EfficientHigh.check ruleR06RRLLRRRRL boxR06RRLLRRRRL = true := by decide +kernel

theorem areaR06RRLLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRRRL boxR06RRLLRRRRL).symm.trans geometryR06RRLLRRRRL) hit

def boxR06RRLLRRRRR : Box := [(58657221360569151,58951981266903670),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(-4978166438104664,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RRLLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06RRLLRRRRR : EfficientHigh.check ruleR06RRLLRRRRR boxR06RRLLRRRRR = true := by decide +kernel

theorem areaR06RRLLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRRRR boxR06RRLLRRRRR).symm.trans geometryR06RRLLRRRRR) hit

theorem areaR06RRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRRRR 2 hit with left | right
  · exact areaR06RRLLRRRRL p w left
  · exact areaR06RRLLRRRRR p w right

theorem areaR06RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRRR 1 hit with left | right
  · exact areaR06RRLLRRRL p w left
  · exact areaR06RRLLRRRR p w right

theorem areaR06RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRR 4 hit with left | right
  · exact areaR06RRLLRRL p w left
  · exact areaR06RRLLRRR p w right

theorem areaR06RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLR 4 hit with left | right
  · exact areaR06RRLLRL p w left
  · exact areaR06RRLLRR p w right

theorem areaR06RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLL 0 hit with left | right
  · exact areaR06RRLLL p w left
  · exact areaR06RRLLR p w right

def boxR06RRLR : Box := [(58362461454234633,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLR : EfficientHigh.check ruleR06RRLR boxR06RRLR = true := by decide +kernel

theorem areaR06RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLR boxR06RRLR).symm.trans geometryR06RRLR) hit

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRL 8 hit with left | right
  · exact areaR06RRLL p w left
  · exact areaR06RRLR p w right

def boxR06RRR : Box := [(58362461454234633,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR06RRRL : Box := [(58362461454234633,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(58362461454234633,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := by decide +kernel

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 8 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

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

theorem source_R06 : stationaryView.lookup (369,205,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(208690013684838987,212227132560853208),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR07L : Box := [(56593902016227524,57772941641565597),(208690013684838987,212227132560853208),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(57772941641565597,58951981266903670),(208690013684838987,212227132560853208),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (369,205,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,57772941641565597),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(57772941641565597,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(57772941641565597,58362461454234633),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08RRLL : Box := [(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08RRLLL : Box := [(58362461454234633,58657221360569151),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRLLL : EfficientHigh.check ruleR08RRLLL boxR08RRLLL = true := by decide +kernel

theorem areaR08RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLL boxR08RRLLL).symm.trans geometryR08RRLLL) hit

def boxR08RRLLR : Box := [(58657221360569151,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08RRLLRL : Box := [(58657221360569151,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08RRLLRLL : Box := [(58657221360569151,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08RRLLRLLL : Box := [(58657221360569151,58951981266903670),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08RRLLRLLL : EfficientHigh.check ruleR08RRLLRLLL boxR08RRLLRLLL = true := by decide +kernel

theorem areaR08RRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLLL boxR08RRLLRLLL).symm.trans geometryR08RRLLRLLL) hit

def boxR08RRLLRLLR : Box := [(58657221360569151,58951981266903670),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08RRLLRLLRL : Box := [(58657221360569151,58951981266903670),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(8159090380113834,9518938776799473),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRLLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 5, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLRLLRL : EfficientHigh.check ruleR08RRLLRLLRL boxR08RRLLRLLRL = true := by decide +kernel

theorem areaR08RRLLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLLRL boxR08RRLLRLLRL).symm.trans geometryR08RRLLRLLRL) hit

def boxR08RRLLRLLRR : Box := [(58657221360569151,58951981266903670),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRLLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLRLLRR : EfficientHigh.check ruleR08RRLLRLLRR boxR08RRLLRLLRR = true := by decide +kernel

theorem areaR08RRLLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLLRR boxR08RRLLRLLRR).symm.trans geometryR08RRLLRLLRR) hit

theorem areaR08RRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLRLLR 2 hit with left | right
  · exact areaR08RRLLRLLRL p w left
  · exact areaR08RRLLRLLRR p w right

theorem areaR08RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLRLL 1 hit with left | right
  · exact areaR08RRLLRLLL p w left
  · exact areaR08RRLLRLLR p w right

def boxR08RRLLRLR : Box := [(58657221360569151,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08RRLLRLRL : Box := [(58657221360569151,58951981266903670),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08RRLLRLRLL : Box := [(58657221360569151,58951981266903670),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(8159090380113834,9518938776799473),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRLLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLRLRLL : EfficientHigh.check ruleR08RRLLRLRLL boxR08RRLLRLRLL = true := by decide +kernel

theorem areaR08RRLLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLRLL boxR08RRLLRLRLL).symm.trans geometryR08RRLLRLRLL) hit

def boxR08RRLLRLRLR : Box := [(58657221360569151,58951981266903670),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(8159090380113834,9518938776799473),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRLLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLRLRLR : EfficientHigh.check ruleR08RRLLRLRLR boxR08RRLLRLRLR = true := by decide +kernel

theorem areaR08RRLLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLRLR boxR08RRLLRLRLR).symm.trans geometryR08RRLLRLRLR) hit

theorem areaR08RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLRLRL 2 hit with left | right
  · exact areaR08RRLLRLRLL p w left
  · exact areaR08RRLLRLRLR p w right

def boxR08RRLLRLRR : Box := [(58657221360569151,58951981266903670),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RRLLRLRR : EfficientHigh.check ruleR08RRLLRLRR boxR08RRLLRLRR = true := by decide +kernel

theorem areaR08RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLRR boxR08RRLLRLRR).symm.trans geometryR08RRLLRLRR) hit

theorem areaR08RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLRLR 1 hit with left | right
  · exact areaR08RRLLRLRL p w left
  · exact areaR08RRLLRLRR p w right

theorem areaR08RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLRL 4 hit with left | right
  · exact areaR08RRLLRLL p w left
  · exact areaR08RRLLRLR p w right

def boxR08RRLLRR : Box := [(58657221360569151,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5112711476972357,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLRR : EfficientHigh.check ruleR08RRLLRR boxR08RRLLRR = true := by decide +kernel

theorem areaR08RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRR boxR08RRLLRR).symm.trans geometryR08RRLLRR) hit

theorem areaR08RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLR 4 hit with left | right
  · exact areaR08RRLLRL p w left
  · exact areaR08RRLLRR p w right

theorem areaR08RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLL 0 hit with left | right
  · exact areaR08RRLLL p w left
  · exact areaR08RRLLR p w right

def boxR08RRLR : Box := [(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLR : EfficientHigh.check ruleR08RRLR boxR08RRLR = true := by decide +kernel

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLR boxR08RRLR).symm.trans geometryR08RRLR) hit

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 8 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08RRRL : Box := [(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08RRRLL : Box := [(58362461454234633,58657221360569151),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRRLL : EfficientHigh.check ruleR08RRRLL boxR08RRRLL = true := by decide +kernel

theorem areaR08RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLL boxR08RRRLL).symm.trans geometryR08RRRLL) hit

def boxR08RRRLR : Box := [(58657221360569151,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08RRRLRL : Box := [(58657221360569151,58951981266903670),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLRL : EfficientHigh.check ruleR08RRRLRL boxR08RRRLRL = true := by decide +kernel

theorem areaR08RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRL boxR08RRRLRL).symm.trans geometryR08RRRLRL) hit

def boxR08RRRLRR : Box := [(58657221360569151,58951981266903670),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLRR : EfficientHigh.check ruleR08RRRLRR boxR08RRRLRR = true := by decide +kernel

theorem areaR08RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRR boxR08RRRLRR).symm.trans geometryR08RRRLRR) hit

theorem areaR08RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLR 1 hit with left | right
  · exact areaR08RRRLRL p w left
  · exact areaR08RRRLRR p w right

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRL 0 hit with left | right
  · exact areaR08RRRLL p w left
  · exact areaR08RRRLR p w right

def boxR08RRRR : Box := [(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RRRR : EfficientHigh.check ruleR08RRRR boxR08RRRR = true := by decide +kernel

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRR boxR08RRRR).symm.trans geometryR08RRRR) hit

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 8 hit with left | right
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

theorem source_R08 : stationaryView.lookup (369,205,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5250469383814216,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (369,243,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(56593902016227524,75458536021636699),(205152894808824767,206921454246831877),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(56593902016227524,75458536021636699),(206921454246831877,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(56593902016227524,75458536021636699),(206921454246831877,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(56593902016227524,75458536021636699),(206921454246831877,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-3229080932824647,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (369,318,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14468598510126792,-8679792605862739),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR11L : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14468598510126792,-8679792605862739),(5439393586742556,6799241983428195),(-4305441243766195,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done))) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14468598510126792,-8679792605862739),(6799241983428195,8159090380113834),(-4305441243766195,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (369,318,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR12L : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,0)]

def boxR12LL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR12LLLL : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR12LLLLL : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def ruleR12LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR12LLLLL : EfficientHigh.check ruleR12LLLLL boxR12LLLLL = true := by decide +kernel

theorem areaR12LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLLL boxR12LLLLL).symm.trans geometryR12LLLLL) hit

def boxR12LLLLR : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR12LLLLRL : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]

def boxR12LLLLRLL : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]

def ruleR12LLLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR12LLLLRLL : EfficientHigh.check ruleR12LLLLRLL boxR12LLLLRLL = true := by decide +kernel

theorem areaR12LLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLLRLL boxR12LLLLRLL).symm.trans geometryR12LLLLRLL) hit

def boxR12LLLLRLR : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(21222713256085320,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]

def ruleR12LLLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR12LLLLRLR : EfficientHigh.check ruleR12LLLLRLR boxR12LLLLRLR = true := by decide +kernel

theorem areaR12LLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLLRLR boxR12LLLLRLR).symm.trans geometryR12LLLLRLR) hit

theorem areaR12LLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLLLRL 2 hit with left | right
  · exact areaR12LLLLRLL p w left
  · exact areaR12LLLLRLR p w right

def boxR12LLLLRR : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-3229080932824647,-2152720621883098)]

def ruleR12LLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR12LLLLRR : EfficientHigh.check ruleR12LLLLRR boxR12LLLLRR = true := by decide +kernel

theorem areaR12LLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLLRR boxR12LLLLRR).symm.trans geometryR12LLLLRR) hit

theorem areaR12LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLLLR 8 hit with left | right
  · exact areaR12LLLLRL p w left
  · exact areaR12LLLLRR p w right

theorem areaR12LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLLL 1 hit with left | right
  · exact areaR12LLLLL p w left
  · exact areaR12LLLLR p w right

def boxR12LLLR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR12LLLRL : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def ruleR12LLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR12LLLRL : EfficientHigh.check ruleR12LLLRL boxR12LLLRL = true := by decide +kernel

theorem areaR12LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLRL boxR12LLLRL).symm.trans geometryR12LLLRL) hit

def boxR12LLLRR : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR12LLLRRL : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]

def boxR12LLLRRLL : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]

def boxR12LLLRRLLL : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-11681380148262274),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]

def ruleR12LLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLLRRLLL : EfficientHigh.check ruleR12LLLRRLLL boxR12LLLRRLLL = true := by decide +kernel

theorem areaR12LLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLRRLLL boxR12LLLRRLLL).symm.trans geometryR12LLLRRLLL) hit

def boxR12LLLRRLLR : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11681380148262274,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]

def ruleR12LLLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLLRRLLR : EfficientHigh.check ruleR12LLLRRLLR boxR12LLLRRLLR = true := by decide +kernel

theorem areaR12LLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLRRLLR boxR12LLLRRLLR).symm.trans geometryR12LLLRRLLR) hit

theorem areaR12LLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLLRRLL 6 hit with left | right
  · exact areaR12LLLRRLLL p w left
  · exact areaR12LLLRRLLR p w right

def boxR12LLLRRLR : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(21222713256085320,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]

def ruleR12LLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR12LLLRRLR : EfficientHigh.check ruleR12LLLRRLR boxR12LLLRRLR = true := by decide +kernel

theorem areaR12LLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLRRLR boxR12LLLRRLR).symm.trans geometryR12LLLRRLR) hit

theorem areaR12LLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLLRRL 2 hit with left | right
  · exact areaR12LLLRRLL p w left
  · exact areaR12LLLRRLR p w right

def boxR12LLLRRR : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6119317785085375),(-3229080932824647,-2152720621883098)]

def ruleR12LLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR12LLLRRR : EfficientHigh.check ruleR12LLLRRR boxR12LLLRRR = true := by decide +kernel

theorem areaR12LLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLRRR boxR12LLLRRR).symm.trans geometryR12LLLRRR) hit

theorem areaR12LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLLRR 8 hit with left | right
  · exact areaR12LLLRRL p w left
  · exact areaR12LLLRRR p w right

theorem areaR12LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLLR 1 hit with left | right
  · exact areaR12LLLRL p w left
  · exact areaR12LLLRR p w right

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLL 0 hit with left | right
  · exact areaR12LLLL p w left
  · exact areaR12LLLR p w right

def boxR12LLR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(6119317785085375,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (369,318,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR13L : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,0)]

def boxR13LL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR13LLLL : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def ruleR13LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LLLL : EfficientHigh.check ruleR13LLLL boxR13LLLL = true := by decide +kernel

theorem areaR13LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLL boxR13LLLL).symm.trans geometryR13LLLL) hit

def boxR13LLLR : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR13LLLRL : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def ruleR13LLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR13LLLRL : EfficientHigh.check ruleR13LLLRL boxR13LLLRL = true := by decide +kernel

theorem areaR13LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLRL boxR13LLLRL).symm.trans geometryR13LLLRL) hit

def boxR13LLLRR : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR13LLLRRL : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]

def boxR13LLLRRLL : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]

def ruleR13LLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LLLRRLL : EfficientHigh.check ruleR13LLLRRLL boxR13LLLRRLL = true := by decide +kernel

theorem areaR13LLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLRRLL boxR13LLLRRLL).symm.trans geometryR13LLLRRLL) hit

def boxR13LLLRRLR : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(21222713256085320,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]

def ruleR13LLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR13LLLRRLR : EfficientHigh.check ruleR13LLLRRLR boxR13LLLRRLR = true := by decide +kernel

theorem areaR13LLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLRRLR boxR13LLLRRLR).symm.trans geometryR13LLLRRLR) hit

theorem areaR13LLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLLRRL 2 hit with left | right
  · exact areaR13LLLRRLL p w left
  · exact areaR13LLLRRLR p w right

def boxR13LLLRRR : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,6119317785085375),(-3229080932824647,-2152720621883098)]

def ruleR13LLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR13LLLRRR : EfficientHigh.check ruleR13LLLRRR boxR13LLLRRR = true := by decide +kernel

theorem areaR13LLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLRRR boxR13LLLRRR).symm.trans geometryR13LLLRRR) hit

theorem areaR13LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLLRR 8 hit with left | right
  · exact areaR13LLLRRL p w left
  · exact areaR13LLLRRR p w right

theorem areaR13LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLLR 1 hit with left | right
  · exact areaR13LLLRL p w left
  · exact areaR13LLLRR p w right

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLL 0 hit with left | right
  · exact areaR13LLLL p w left
  · exact areaR13LLLR p w right

def boxR13LLR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(6119317785085375,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (369,318,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2421810699618486,-2152720621883098)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2421810699618486,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨47334172207806976,[6, 0, 9, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨24723421830120960,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2421810699618486,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (369,427,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61899580330248853,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2421810699618486,-2152720621883098)]

def boxR15L : Box := [(61899580330248853,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2421810699618486,-2287265660750792)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨52467571899813120,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2328597928859904,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨1412136120923392,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨7850483986300160,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨870491105920512,[9, 2, 10, 3, 1, 11, 6, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨3205482361670656,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3922830634440192,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(61899580330248853,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2287265660750792,-2152720621883098)]

def boxR15RL : Box := [(61899580330248853,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2287265660750792,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨52467571899813120,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2328597928859904,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨1412136120923392,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨7850483986300160,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨870491105920512,[9, 2, 10, 3, 1, 11, 6, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨3205482361670656,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3922830634440192,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(61899580330248853,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2287265660750792,-2152720621883098)]

def boxR15RRL : Box := [(61899580330248853,62194340236583371),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2287265660750792,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨52467571899813120,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2328597928859904,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨1412136120923392,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨7850483986300160,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨870491105920512,[9, 2, 10, 3, 1, 11, 6, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨3205482361670656,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3922830634440192,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit

def boxR15RRR : Box := [(62194340236583371,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2287265660750792,-2152720621883098)]

def boxR15RRRL : Box := [(62194340236583371,62489100142917890),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2287265660750792,-2152720621883098)]

def ruleR15RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRL : EfficientHigh.check ruleR15RRRL boxR15RRRL = true := by decide +kernel

theorem areaR15RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRL boxR15RRRL).symm.trans geometryR15RRRL) hit

def boxR15RRRR : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2287265660750792,-2152720621883098)]

def boxR15RRRRL : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2379734694199868,2549715743785573),(-2287265660750792,-2152720621883098)]

def boxR15RRRRLL : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2379734694199868,2549715743785573),(-2287265660750792,-2152720621883098)]

def ruleR15RRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR15RRRRLL : EfficientHigh.check ruleR15RRRRLL boxR15RRRRLL = true := by decide +kernel

theorem areaR15RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRLL boxR15RRRRLL).symm.trans geometryR15RRRRLL) hit

def boxR15RRRRLR : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2379734694199868,2549715743785573),(-2287265660750792,-2152720621883098)]

def ruleR15RRRRLR : FullHigh.Rule := .corner [⟨⟨52467571899813120,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2328597928859904,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨1412136120923392,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨7850483986300160,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨870491105920512,[9, 2, 10, 3, 1, 11, 6, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨3205482361670656,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3922830634440192,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRRLR : EfficientHigh.check ruleR15RRRRLR boxR15RRRRLR = true := by decide +kernel

theorem areaR15RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRLR boxR15RRRRLR).symm.trans geometryR15RRRRLR) hit

theorem areaR15RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRRL 2 hit with left | right
  · exact areaR15RRRRLL p w left
  · exact areaR15RRRRLR p w right

def boxR15RRRRR : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2549715743785573,2719696793371278),(-2287265660750792,-2152720621883098)]

def boxR15RRRRRL : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2549715743785573,2719696793371278),(-2287265660750792,-2152720621883098)]

def ruleR15RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR15RRRRRL : EfficientHigh.check ruleR15RRRRRL boxR15RRRRRL = true := by decide +kernel

theorem areaR15RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRRL boxR15RRRRRL).symm.trans geometryR15RRRRRL) hit

def boxR15RRRRRR : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2549715743785573,2719696793371278),(-2287265660750792,-2152720621883098)]

def boxR15RRRRRRL : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2549715743785573,2634706268578425),(-2287265660750792,-2152720621883098)]

def ruleR15RRRRRRL : FullHigh.Rule := .corner [⟨⟨52467571899813120,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2328597928859904,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨1412136120923392,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨7850483986300160,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨870491105920512,[9, 2, 10, 3, 1, 11, 6, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨3205482361670656,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3922830634440192,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRRRRL : EfficientHigh.check ruleR15RRRRRRL boxR15RRRRRRL = true := by decide +kernel

theorem areaR15RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRRRL boxR15RRRRRRL).symm.trans geometryR15RRRRRRL) hit

def boxR15RRRRRRR : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2634706268578425,2719696793371278),(-2287265660750792,-2152720621883098)]

def boxR15RRRRRRRL : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2634706268578425,2719696793371278),(-2287265660750792,-2152720621883098)]

def boxR15RRRRRRRLL : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14278408165199210),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2634706268578425,2719696793371278),(-2287265660750792,-2152720621883098)]

def boxR15RRRRRRRLLL : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14278408165199210),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2634706268578425,2719696793371278),(-2287265660750792,-2152720621883098)]

def ruleR15RRRRRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRRRRRLLL : EfficientHigh.check ruleR15RRRRRRRLLL boxR15RRRRRRRLLL = true := by decide +kernel

theorem areaR15RRRRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRRRRLLL boxR15RRRRRRRLLL).symm.trans geometryR15RRRRRRRLLL) hit

def boxR15RRRRRRRLLR : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2634706268578425,2719696793371278),(-2287265660750792,-2152720621883098)]

def ruleR15RRRRRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RRRRRRRLLR : EfficientHigh.check ruleR15RRRRRRRLLR boxR15RRRRRRRLLR = true := by decide +kernel

theorem areaR15RRRRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRRRRLLR boxR15RRRRRRRLLR).symm.trans geometryR15RRRRRRRLLR) hit

theorem areaR15RRRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRRRRRLL 4 hit with left | right
  · exact areaR15RRRRRRRLLL p w left
  · exact areaR15RRRRRRRLLR p w right

def boxR15RRRRRRRLR : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(6189958033024885,7074237752028440),(13598483966856391,14278408165199210),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2634706268578425,2719696793371278),(-2287265660750792,-2152720621883098)]

def ruleR15RRRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRRRRRLR : EfficientHigh.check ruleR15RRRRRRRLR boxR15RRRRRRRLR = true := by decide +kernel

theorem areaR15RRRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRRRRLR boxR15RRRRRRRLR).symm.trans geometryR15RRRRRRRLR) hit

theorem areaR15RRRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRRRRRL 2 hit with left | right
  · exact areaR15RRRRRRRLL p w left
  · exact areaR15RRRRRRRLR p w right

def boxR15RRRRRRRR : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2634706268578425,2719696793371278),(-2287265660750792,-2152720621883098)]

def boxR15RRRRRRRRL : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,6189958033024885),(14278408165199210,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2634706268578425,2719696793371278),(-2287265660750792,-2152720621883098)]

def boxR15RRRRRRRRLL : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,6189958033024885),(14278408165199210,14958332363542030),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2634706268578425,2719696793371278),(-2287265660750792,-2152720621883098)]

def ruleR15RRRRRRRRLL : FullHigh.Rule := .corner [⟨⟨52467571899813120,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2328597928859904,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨1412136120923392,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨7850483986300160,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨870491105920512,[9, 2, 10, 3, 1, 11, 6, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨3205482361670656,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3922830634440192,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))

theorem geometryR15RRRRRRRRLL : EfficientHigh.check ruleR15RRRRRRRRLL boxR15RRRRRRRRLL = true := by decide +kernel

theorem areaR15RRRRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRRRRRLL boxR15RRRRRRRRLL).symm.trans geometryR15RRRRRRRRLL) hit

def boxR15RRRRRRRRLR : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,6189958033024885),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2634706268578425,2719696793371278),(-2287265660750792,-2152720621883098)]

def ruleR15RRRRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR15RRRRRRRRLR : EfficientHigh.check ruleR15RRRRRRRRLR boxR15RRRRRRRRLR = true := by decide +kernel

theorem areaR15RRRRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRRRRRLR boxR15RRRRRRRRLR).symm.trans geometryR15RRRRRRRRLR) hit

theorem areaR15RRRRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRRRRRRL 4 hit with left | right
  · exact areaR15RRRRRRRRLL p w left
  · exact areaR15RRRRRRRRLR p w right

def boxR15RRRRRRRRR : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(6189958033024885,7074237752028440),(14278408165199210,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2634706268578425,2719696793371278),(-2287265660750792,-2152720621883098)]

def ruleR15RRRRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15RRRRRRRRR : EfficientHigh.check ruleR15RRRRRRRRR boxR15RRRRRRRRR = true := by decide +kernel

theorem areaR15RRRRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRRRRRR boxR15RRRRRRRRR).symm.trans geometryR15RRRRRRRRR) hit

theorem areaR15RRRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRRRRRR 2 hit with left | right
  · exact areaR15RRRRRRRRL p w left
  · exact areaR15RRRRRRRRR p w right

theorem areaR15RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRRRRR 3 hit with left | right
  · exact areaR15RRRRRRRL p w left
  · exact areaR15RRRRRRRR p w right

theorem areaR15RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRRRR 7 hit with left | right
  · exact areaR15RRRRRRL p w left
  · exact areaR15RRRRRRR p w right

theorem areaR15RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRRR 2 hit with left | right
  · exact areaR15RRRRRL p w left
  · exact areaR15RRRRRR p w right

theorem areaR15RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRR 7 hit with left | right
  · exact areaR15RRRRL p w left
  · exact areaR15RRRRR p w right

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRR 1 hit with left | right
  · exact areaR15RRRL p w left
  · exact areaR15RRRR p w right

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 0 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (369,434,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0369B000
