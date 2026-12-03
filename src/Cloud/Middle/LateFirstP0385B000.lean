import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0385B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(198078657056796327,212227132560853208),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(198078657056796327,212227132560853208),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR00LL : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(198078657056796327,212227132560853208),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(198078657056796327,212227132560853208),(-5439393586742557,0),(-4305441243766195,0),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 9, 1, 3, 6, 4, 10]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,75458536021636699),(213995691998860318,215764251436867428),(198078657056796327,212227132560853208),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (385,312,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(198078657056796327,212227132560853208),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 6, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (385,312,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR02LL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR02LLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit

def boxR02LLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 1, 5, 6, 4, 10]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (2,3) (.branch (2,1) .done (.branch (1,0) (.branch (0,1) .done .done) .done)) .done)))) .done)

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,75458536021636699),(215764251436867428,219301370312881648),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (385,312,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨53228738777012480,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨18828855260915456,[0, 2, 8, 12, 1, 5, 6]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (0,0) .done .done))))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (385,312,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04LL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04LLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit

def boxR04LLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 5, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,75458536021636699),(215764251436867428,219301370312881648),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (385,312,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR05LL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR05LLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit

def boxR05LLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR05LLRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR05LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 1, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR05LLRL : EfficientHigh.check ruleR05LLRL boxR05LLRL = true := by decide +kernel

theorem areaR05LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRL boxR05LLRL).symm.trans geometryR05LLRL) hit

def boxR05LLRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR05LLRR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05LLRR : EfficientHigh.check ruleR05LLRR boxR05LLRR = true := by decide +kernel

theorem areaR05LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRR boxR05LLRR).symm.trans geometryR05LLRR) hit

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLR 6 hit with left | right
  · exact areaR05LLRL p w left
  · exact areaR05LLRR p w right

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,75458536021636699),(215764251436867428,219301370312881648),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (385,312,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 12, 1, 3, 6, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)) .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (385,312,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07LL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07LLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit

def boxR07LLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07LLRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07LLRLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07LLRLLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR07LLRLLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07LLRLLL : EfficientHigh.check ruleR07LLRLLL boxR07LLRLLL = true := by decide +kernel

theorem areaR07LLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRLLL boxR07LLRLLL).symm.trans geometryR07LLRLLL) hit

def boxR07LLRLLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07LLRLLRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR07LLRLLRL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07LLRLLRL : EfficientHigh.check ruleR07LLRLLRL boxR07LLRLLRL = true := by decide +kernel

theorem areaR07LLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRLLRL boxR07LLRLLRL).symm.trans geometryR07LLRLLRL) hit

def boxR07LLRLLRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07LLRLLRRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07LLRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 8, 12, 1, 5, 6, 10]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR07LLRLLRRL : EfficientHigh.check ruleR07LLRLLRRL boxR07LLRLLRRL = true := by decide +kernel

theorem areaR07LLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRLLRRL boxR07LLRLLRRL).symm.trans geometryR07LLRLLRRL) hit

def boxR07LLRLLRRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07LLRLLRRRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07LLRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,0) .done (.branch (2,3) .done (.branch (2,1) (.branch (1,1) .done .done) .done))))

theorem geometryR07LLRLLRRRL : EfficientHigh.check ruleR07LLRLLRRRL boxR07LLRLLRRRL = true := by decide +kernel

theorem areaR07LLRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRLLRRRL boxR07LLRLLRRRL).symm.trans geometryR07LLRLLRRRL) hit

def boxR07LLRLLRRRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07LLRLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 1, 5, 6, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLRLLRRRR : EfficientHigh.check ruleR07LLRLLRRRR boxR07LLRLLRRRR = true := by decide +kernel

theorem areaR07LLRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRLLRRRR boxR07LLRLLRRRR).symm.trans geometryR07LLRLLRRRR) hit

theorem areaR07LLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLRLLRRR 6 hit with left | right
  · exact areaR07LLRLLRRRL p w left
  · exact areaR07LLRLLRRRR p w right

theorem areaR07LLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLRLLRR 8 hit with left | right
  · exact areaR07LLRLLRRL p w left
  · exact areaR07LLRLLRRR p w right

theorem areaR07LLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLRLLR 5 hit with left | right
  · exact areaR07LLRLLRL p w left
  · exact areaR07LLRLLRR p w right

theorem areaR07LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLRLL 5 hit with left | right
  · exact areaR07LLRLLL p w left
  · exact areaR07LLRLLR p w right

def boxR07LLRLR : Box := [(66026219018932111,75458536021636699),(213995691998860318,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR07LLRLR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07LLRLR : EfficientHigh.check ruleR07LLRLR boxR07LLRLR = true := by decide +kernel

theorem areaR07LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRLR boxR07LLRLR).symm.trans geometryR07LLRLR) hit

theorem areaR07LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLRL 1 hit with left | right
  · exact areaR07LLRLL p w left
  · exact areaR07LLRLR p w right

def boxR07LLRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR07LLRR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07LLRR : EfficientHigh.check ruleR07LLRR boxR07LLRR = true := by decide +kernel

theorem areaR07LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRR boxR07LLRR).symm.trans geometryR07LLRR) hit

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLR 6 hit with left | right
  · exact areaR07LLRL p w left
  · exact areaR07LLRR p w right

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,75458536021636699),(215764251436867428,219301370312881648),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (385,312,7,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR08LL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR08LLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit

def boxR08LLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 1, 3, 6, 4, 10]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,75458536021636699),(215764251436867428,219301370312881648),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (385,312,8,0) = some boxR08 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0385B000
