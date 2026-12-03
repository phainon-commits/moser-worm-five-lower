import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0800B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(339563412097365133,367860363105478894),(0,7074237752028440),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(339563412097365133,367860363105478894),(0,7074237752028440),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,75458536021636699),(339563412097365133,367860363105478894),(0,7074237752028440),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (800,209,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(339563412097365133,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(339563412097365133,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR01LL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR01LLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

theorem exactR01LLL : native3View.lookup (800,1065,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(800,1065,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨6969695587234048,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨3686267938499328,[9, 2, 7, 1, 3, 4, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨58737891817172480,[0, 9, 2, 10, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2663738695022080,[2, 1, 8, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨6969695587234048,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨3686267938499328,[9, 2, 7, 1, 3, 4, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨58737891817172480,[0, 9, 2, 10, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2663738695022080,[2, 1, 8, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,75458536021636699),(339563412097365133,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨6969695587234048,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨3686267938499328,[9, 2, 7, 1, 3, 4, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨58737891817172480,[0, 9, 2, 10, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2663738695022080,[2, 1, 8, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (0,0) .done (.branch (1,0) .done .done)) .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (800,1065,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨243110805631744,[7, 1, 8, 5, 12, 0, 2]⟩,.terminal⟩,⟨⟨36131584965686528,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨33528544974151168,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2154353292458496,[7, 1, 8, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (800,1367,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨243110805631744,[7, 1, 8, 5, 12, 0, 2]⟩,.terminal⟩,⟨⟨36131584965686528,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨33528544974151168,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2154353292458496,[7, 1, 8, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (800,1367,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨243110805631744,[7, 1, 8, 5, 12, 0, 2]⟩,.terminal⟩,⟨⟨36131584965686528,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨33528544974151168,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2154353292458496,[7, 1, 8, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(66026219018932111,70742377520284405),(350174768725407793,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(66026219018932111,70742377520284405),(350174768725407793,353711887601422013),(0,3537118876014220),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (800,1367,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(800,1367,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(66026219018932111,70742377520284405),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨243110805631744,[7, 1, 8, 5, 12, 0, 2]⟩,.terminal⟩,⟨⟨36131584965686528,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨33528544974151168,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2154353292458496,[7, 1, 8, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨243110805631744,[7, 1, 8, 5, 12, 0, 2]⟩,.terminal⟩,⟨⟨36131584965686528,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨33528544974151168,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2154353292458496,[7, 1, 8, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (800,1367,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨243110805631744,[7, 1, 8, 5, 12, 0, 2]⟩,.terminal⟩,⟨⟨36131584965686528,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨33528544974151168,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2154353292458496,[7, 1, 8, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (800,1367,3,0) = some boxR05 := by native_decide
end FifthStrict.CloudMiddle.Native3P0800B000
