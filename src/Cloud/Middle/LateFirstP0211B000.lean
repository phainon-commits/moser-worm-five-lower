import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0211B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-5919981710178518,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(81353734148327062,82238013867330617),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-5919981710178518,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-5919981710178518,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]

def boxR00RL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]

def boxR00RLL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]

def boxR00RLLL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(0,2719696793371278),(0,4305441243766194)]

def boxR00RLLLL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(0,2719696793371278),(0,4305441243766194)]

def ruleR00RLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00RLLLL : EfficientHigh.check ruleR00RLLLL boxR00RLLLL = true := by decide +kernel

theorem areaR00RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLLL boxR00RLLLL).symm.trans geometryR00RLLLL) hit

def boxR00RLLLR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(0,2719696793371278),(0,4305441243766194)]

def ruleR00RLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLLLR : EfficientHigh.check ruleR00RLLLR boxR00RLLLR = true := by decide +kernel

theorem areaR00RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLLR boxR00RLLLR).symm.trans geometryR00RLLLR) hit

theorem areaR00RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLLL 4 hit with left | right
  · exact areaR00RLLLL p w left
  · exact areaR00RLLLR p w right

def boxR00RLLR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR00RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 3, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLLR : EfficientHigh.check ruleR00RLLR boxR00RLLR = true := by decide +kernel

theorem areaR00RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLR boxR00RLLR).symm.trans geometryR00RLLR) hit

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLL 7 hit with left | right
  · exact areaR00RLLL p w left
  · exact areaR00RLLR p w right

def boxR00RLR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]

def boxR00RRL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]

def boxR00RRLL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(0,2719696793371278),(0,4305441243766194)]

def boxR00RRLLL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(0,2719696793371278),(0,4305441243766194)]

def ruleR00RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 12, 1, 3, 7, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR00RRLLL : EfficientHigh.check ruleR00RRLLL boxR00RRLLL = true := by decide +kernel

theorem areaR00RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLL boxR00RRLLL).symm.trans geometryR00RRLLL) hit

def boxR00RRLLR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(0,2719696793371278),(0,4305441243766194)]

def ruleR00RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRLLR : EfficientHigh.check ruleR00RRLLR boxR00RRLLR = true := by decide +kernel

theorem areaR00RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLR boxR00RRLLR).symm.trans geometryR00RRLLR) hit

theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLL 4 hit with left | right
  · exact areaR00RRLLL p w left
  · exact areaR00RRLLR p w right

def boxR00RRLR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR00RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 12, 9, 3, 4, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 3 6 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR00RRLR : EfficientHigh.check ruleR00RRLR boxR00RRLR = true := by decide +kernel

theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLR boxR00RRLR).symm.trans geometryR00RRLR) hit

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 7 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right

def boxR00RRR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]

def boxR00RRRL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(0,2719696793371278),(0,4305441243766194)]

def boxR00RRRLL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(0,2719696793371278),(0,4305441243766194)]

def ruleR00RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00RRRLL : EfficientHigh.check ruleR00RRRLL boxR00RRRLL = true := by decide +kernel

theorem areaR00RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLL boxR00RRRLL).symm.trans geometryR00RRRLL) hit

def boxR00RRRLR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(0,2719696793371278),(0,4305441243766194)]

def ruleR00RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRRLR : EfficientHigh.check ruleR00RRRLR boxR00RRRLR = true := by decide +kernel

theorem areaR00RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLR boxR00RRRLR).symm.trans geometryR00RRRLR) hit

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRL 4 hit with left | right
  · exact areaR00RRRLL p w left
  · exact areaR00RRRLR p w right

def boxR00RRRR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 3, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (2,3) .done .done) .done)

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 7 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (211,164,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-5919981710178518,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(81353734148327062,82238013867330617),(212227132560853208,219301370312881648),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-5919981710178518,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(212227132560853208,219301370312881648),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-5919981710178518,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done)) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (211,164,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-5919981710178518),(0,5439393586742556),(0,4305441243766194)]

def boxR02L : Box := [(56593902016227524,66026219018932111),(81353734148327062,82238013867330617),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-5919981710178518),(0,5439393586742556),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-5919981710178518),(0,5439393586742556),(0,4305441243766194)]

def boxR02RL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(0,5439393586742556),(0,4305441243766194)]

def boxR02RLL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(0,5439393586742556),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 3, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit

def boxR02RLR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(0,5439393586742556),(0,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(0,5439393586742556),(0,4305441243766194)]

def boxR02RRL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(0,5439393586742556),(0,4305441243766194)]

def boxR02RRLL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(0,2719696793371278),(0,4305441243766194)]

def boxR02RRLLL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(0,2719696793371278),(0,4305441243766194)]

def ruleR02RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 12, 1, 3, 7, 4, 10]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR02RRLLL : EfficientHigh.check ruleR02RRLLL boxR02RRLLL = true := by decide +kernel

theorem areaR02RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLLL boxR02RRLLL).symm.trans geometryR02RRLLL) hit

def boxR02RRLLR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(0,2719696793371278),(0,4305441243766194)]

def ruleR02RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RRLLR : EfficientHigh.check ruleR02RRLLR boxR02RRLLR = true := by decide +kernel

theorem areaR02RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLLR boxR02RRLLR).symm.trans geometryR02RRLLR) hit

theorem areaR02RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRLL 4 hit with left | right
  · exact areaR02RRLLL p w left
  · exact areaR02RRLLR p w right

def boxR02RRLR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,2719696793371278),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR02RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 3, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

theorem geometryR02RRLR : EfficientHigh.check ruleR02RRLR boxR02RRLR = true := by decide +kernel

theorem areaR02RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLR boxR02RRLR).symm.trans geometryR02RRLR) hit

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRL 7 hit with left | right
  · exact areaR02RRLL p w left
  · exact areaR02RRLR p w right

def boxR02RRR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(0,5439393586742556),(0,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨32604445234640384,[8, 5, 12, 1, 3, 4, 10, 0]⟩,.terminal⟩,⟨⟨21887751247869184,[0, 5, 1, 7]⟩,.terminal⟩,⟨⟨16251317656850944,[8, 5, 1, 3, 4, 10, 0]⟩,.terminal⟩,⟨⟨1314079898567424,[8, 5, 12, 1, 4, 10, 0]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (211,164,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 3, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,3) .done .done))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]

def boxR03RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-5381801554707744,-4843621399236970),(0,5439393586742556),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 3, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,3) (.branch (0,1) (.branch (2,0) .done .done) .done) .done))

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4843621399236970,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done))

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (211,164,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-3767261088295421),(0,5439393586742556),(0,4305441243766194)]

def boxR04L : Box := [(56593902016227524,66026219018932111),(81353734148327062,82238013867330617),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-3767261088295421),(0,5439393586742556),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-3767261088295421),(0,5439393586742556),(0,4305441243766194)]

def boxR04RL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(0,5439393586742556),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(0,5439393586742556),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 3, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (211,180,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 10, 0]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def boxR05RLL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,221069929750888758),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 10, 0]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit

def boxR05RLR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def boxR05RLRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def boxR05RLRLL : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def boxR05RLRLLL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def ruleR05RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 4, 10]⟩,.terminal⟩] .done

theorem geometryR05RLRLLL : EfficientHigh.check ruleR05RLRLLL boxR05RLRLLL = true := by decide +kernel

theorem areaR05RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLL boxR05RLRLLL).symm.trans geometryR05RLRLLL) hit

def boxR05RLRLLR : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def ruleR05RLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 10, 0]⟩,.terminal⟩] .done

theorem geometryR05RLRLLR : EfficientHigh.check ruleR05RLRLLR boxR05RLRLLR = true := by decide +kernel

theorem areaR05RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLR boxR05RLRLLR).symm.trans geometryR05RLRLLR) hit

theorem areaR05RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRLL 0 hit with left | right
  · exact areaR05RLRLLL p w left
  · exact areaR05RLRLLR p w right

def boxR05RLRLR : Box := [(66026219018932111,75458536021636699),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def ruleR05RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 10, 0]⟩,.terminal⟩] .done

theorem geometryR05RLRLR : EfficientHigh.check ruleR05RLRLR boxR05RLRLR = true := by decide +kernel

theorem areaR05RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLR boxR05RLRLR).symm.trans geometryR05RLRLR) hit

theorem areaR05RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRL 0 hit with left | right
  · exact areaR05RLRLL p w left
  · exact areaR05RLRLR p w right

def boxR05RLRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def boxR05RLRRL : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def ruleR05RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 4, 10]⟩,.terminal⟩] .done

theorem geometryR05RLRRL : EfficientHigh.check ruleR05RLRRL boxR05RLRRL = true := by decide +kernel

theorem areaR05RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRRL boxR05RLRRL).symm.trans geometryR05RLRRL) hit

def boxR05RLRRR : Box := [(66026219018932111,75458536021636699),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def ruleR05RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 10, 0]⟩,.terminal⟩] .done

theorem geometryR05RLRRR : EfficientHigh.check ruleR05RLRRR boxR05RLRRR = true := by decide +kernel

theorem areaR05RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRRR boxR05RLRRR).symm.trans geometryR05RLRRR) hit

theorem areaR05RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRR 0 hit with left | right
  · exact areaR05RLRRL p w left
  · exact areaR05RLRRR p w right

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLR 3 hit with left | right
  · exact areaR05RLRL p w left
  · exact areaR05RLRR p w right

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(3229080932824645,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 10, 0]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (211,268,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 10, 0]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def boxR06RLL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,221069929750888758),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 10, 0]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit

def boxR06RLR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def boxR06RLRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def boxR06RLRLL : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def ruleR06RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 12, 9, 7, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLL : EfficientHigh.check ruleR06RLRLL boxR06RLRLL = true := by decide +kernel

theorem areaR06RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLL boxR06RLRLL).symm.trans geometryR06RLRLL) hit

def boxR06RLRLR : Box := [(66026219018932111,75458536021636699),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def ruleR06RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 10, 0]⟩,.terminal⟩] .done

theorem geometryR06RLRLR : EfficientHigh.check ruleR06RLRLR boxR06RLRLR = true := by decide +kernel

theorem areaR06RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLR boxR06RLRLR).symm.trans geometryR06RLRLR) hit

theorem areaR06RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRL 0 hit with left | right
  · exact areaR06RLRLL p w left
  · exact areaR06RLRLR p w right

def boxR06RLRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def boxR06RLRRL : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def boxR06RLRRLL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def boxR06RLRRLLL : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def ruleR06RLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 4, 10]⟩,.terminal⟩] .done

theorem geometryR06RLRRLLL : EfficientHigh.check ruleR06RLRRLLL boxR06RLRRLLL = true := by decide +kernel

theorem areaR06RLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRLLL boxR06RLRRLLL).symm.trans geometryR06RLRRLLL) hit

def boxR06RLRRLLR : Box := [(58951981266903670,61310060517579817),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def ruleR06RLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 10, 0]⟩,.terminal⟩] .done

theorem geometryR06RLRRLLR : EfficientHigh.check ruleR06RLRRLLR boxR06RLRRLLR = true := by decide +kernel

theorem areaR06RLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRLLR boxR06RLRRLLR).symm.trans geometryR06RLRRLLR) hit

theorem areaR06RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRRLL 0 hit with left | right
  · exact areaR06RLRRLLL p w left
  · exact areaR06RLRRLLR p w right

def boxR06RLRRLR : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def ruleR06RLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 10, 0]⟩,.terminal⟩] .done

theorem geometryR06RLRRLR : EfficientHigh.check ruleR06RLRRLR boxR06RLRRLR = true := by decide +kernel

theorem areaR06RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRLR boxR06RLRRLR).symm.trans geometryR06RLRRLR) hit

theorem areaR06RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRRL 0 hit with left | right
  · exact areaR06RLRRLL p w left
  · exact areaR06RLRRLR p w right

def boxR06RLRRR : Box := [(66026219018932111,75458536021636699),(99039328528398163,113187804032455044),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]

def ruleR06RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 10, 0]⟩,.terminal⟩] .done

theorem geometryR06RLRRR : EfficientHigh.check ruleR06RLRRR boxR06RLRRR = true := by decide +kernel

theorem areaR06RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRR boxR06RLRRR).symm.trans geometryR06RLRRR) hit

theorem areaR06RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRR 0 hit with left | right
  · exact areaR06RLRRL p w left
  · exact areaR06RLRRR p w right

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLR 3 hit with left | right
  · exact areaR06RLRL p w left
  · exact areaR06RLRR p w right

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(3229080932824645,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 10, 0]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (211,268,3,0) = some boxR06 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0211B000
