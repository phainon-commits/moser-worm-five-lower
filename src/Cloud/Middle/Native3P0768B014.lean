import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR00LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR00LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,3521,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,3541,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR02RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR02RRL : native3View.lookup (768,3553,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,3553,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,3553,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR03RRL : native3View.lookup (768,3562,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,3562,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,3562,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR04LRL : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,3562,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨32248658488461056,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨9666532475687680,[7, 1, 4, 0, 9, 2]⟩,(.rotate 2 .terminal)⟩,⟨⟨30142403073779200,[9, 2, 7, 1, 8, 4, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,3602,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 0]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 0]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR06RRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

theorem exactR06RRL : native3View.lookup (768,3624,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,3624,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

theorem exactR06RRR : native3View.lookup (768,3624,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,3624,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,3624,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR07LL : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 0]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR07RRL : Box := [(66026219018932111,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

theorem exactR07RRL : native3View.lookup (768,3624,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,3624,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 0]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,3624,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR08LL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR08LRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

theorem exactR08LRL : native3View.lookup (768,3624,3,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,3624,3,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

theorem exactR08LRR : native3View.lookup (768,3624,4,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,3624,4,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR08RL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 0]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 0]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,3624,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR09RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR09RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,3716,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,0) (.branch (1,1) (.branch (0,1) .done .done) .done) .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,3716,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,3785,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (1,1) (.branch (1,3) (.branch (0,0) (.branch (2,0) .done .done) .done) .done) .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,3810,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,3810,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR14LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR14LRL : native3View.lookup (768,3830,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,3830,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR14LRR : native3View.lookup (768,3830,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,3830,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done))

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR14RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR14RRL : native3View.lookup (768,3830,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,3830,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR14RRR : native3View.lookup (768,3830,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,3830,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,3830,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR15LRL : native3View.lookup (768,3830,4,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,3830,4,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,3830,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B014
