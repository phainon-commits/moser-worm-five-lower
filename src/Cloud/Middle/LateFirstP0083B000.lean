import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0083B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-2690900777353873,-2152720621883098),(0,5439393586742556),(0,4305441243766194)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-2690900777353873,-2152720621883098),(0,5439393586742556),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-2690900777353873,-2152720621883098),(0,5439393586742556),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (83,125,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-3229080932824647,-2690900777353873),(0,5439393586742556),(0,4305441243766194)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-3229080932824647,-2690900777353873),(0,5439393586742556),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-3229080932824647,-2690900777353873),(0,5439393586742556),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (83,125,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-3767261088295421,-3229080932824647),(0,5439393586742556),(0,4305441243766194)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-3767261088295421,-3229080932824647),(0,5439393586742556),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-3767261088295421,-3229080932824647),(0,5439393586742556),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (83,125,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,3693337202571910)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (83,194,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4485954163742488),(0,2719696793371278),(0,4051655838716493)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (83,194,1,0) = some boxR04 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0083B000
