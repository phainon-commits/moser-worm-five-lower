import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B044
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (784,7584,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7584,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨46829891931082240,[2, 7, 10, 1, 11, 8, 3, 5, 4, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20031432648028672,[2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5196269458817024,[2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨46829891931082240,[2, 7, 10, 1, 11, 8, 3, 5, 4, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20031432648028672,[2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5196269458817024,[2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)) .done) .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨46829891931082240,[2, 7, 10, 1, 11, 8, 3, 5, 4, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20031432648028672,[2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5196269458817024,[2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (784,7584,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR01LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR01LLR : native3View.lookup (784,7584,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7584,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨46829891931082240,[2, 7, 10, 1, 11, 8, 3, 5, 4, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20031432648028672,[2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5196269458817024,[2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (784,7584,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LLL : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,7598,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 7, 10, 1, 3]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR03RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 7, 10, 1, 3]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,7705,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR04LRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 7, 10, 1, 3]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

theorem exactR04LRR : native3View.lookup (784,7705,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7705,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 7, 10, 1, 3]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (784,7705,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 10, 1, 3]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR05RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-4305441243766195,0)]

theorem exactR05RRL : native3View.lookup (784,7705,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7705,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

theorem exactR05RRR : native3View.lookup (784,7705,2,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7705,2,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,7705,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR06LRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 10, 1, 3]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR06RRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-4305441243766195,0)]

theorem exactR06RRL : native3View.lookup (784,7705,3,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7705,3,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 10, 1, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (784,7705,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨41926132546578432,[2, 10, 1, 11, 3, 12, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25953665012861696,[10, 1, 11, 4, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4177796478487808,[2, 10, 1, 11, 12, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (784,7725,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨41926132546578432,[2, 10, 1, 11, 3, 12, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25953665012861696,[10, 1, 11, 4, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4177796478487808,[2, 10, 1, 11, 12, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨41926132546578432,[2, 10, 1, 11, 3, 12, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25953665012861696,[10, 1, 11, 4, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4177796478487808,[2, 10, 1, 11, 12, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,7725,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨41926132546578432,[2, 10, 1, 11, 3, 12, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25953665012861696,[10, 1, 11, 4, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4177796478487808,[2, 10, 1, 11, 12, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨41926132546578432,[2, 10, 1, 11, 3, 12, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25953665012861696,[10, 1, 11, 4, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4177796478487808,[2, 10, 1, 11, 12, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,7725,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 7, 10, 1, 3]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,7727,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,7727,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 10, 1, 8, 3]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (784,7727,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR13LRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 10, 1, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (784,7727,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR14LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

theorem exactR14LRL : native3View.lookup (784,7770,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7770,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

theorem exactR14LRR : native3View.lookup (784,7770,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,7770,1,0),boxR14LRR,exactR14LRR,hit⟩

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

def boxR14R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨47631846806731264,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16923551077869824,[10, 1, 11, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7502196153326848,[10, 1, 11, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (784,7770,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨47631846806731264,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16923551077869824,[10, 1, 11, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7502196153326848,[10, 1, 11, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (784,7770,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B044
