import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0770B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR00LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR00LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (770,1287,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1287,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR00LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR00LRL : native3View.lookup (770,1287,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1287,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (770,1287,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (770,1341,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR02LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR02LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

theorem exactR02LLL : native3View.lookup (770,1344,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1344,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] (.branch (2,3) (.branch (1,3) .done (.branch (1,0) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)) .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR02RL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR02RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 8, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (770,1344,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR03LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR03LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

theorem exactR03LLR : native3View.lookup (770,1376,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1376,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (770,1376,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 8, 12]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (770,1376,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR05RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR05RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (770,1447,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1447,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-19037877553598949,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (770,1447,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1447,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (770,1447,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (770,1447,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1447,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR06RRR : native3View.lookup (770,1447,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1447,3,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (770,1447,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (1,1) .done .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (770,1447,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR08LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR08LRR : native3View.lookup (770,1521,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1521,0,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR08RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (770,1521,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (770,1521,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR10LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨17511635803692544,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44352097932597760,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5385694970631936,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨4808165331005696,[7, 1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨17511635803692544,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44352097932597760,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5385694970631936,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨4808165331005696,[7, 1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (770,1720,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨17511635803692544,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44352097932597760,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5385694970631936,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨4808165331005696,[7, 1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (770,1720,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR12L : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR12LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR12LLL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR12LLR : native3View.lookup (770,1729,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1729,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR12LRL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR12LRR : native3View.lookup (770,1729,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1729,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (770,1729,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR13L : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR13LL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR13LLL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR13LLL : native3View.lookup (770,1729,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1729,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR13LRL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR13LRR : native3View.lookup (770,1729,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1729,3,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def boxR13RL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def boxR13RLL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR13RLR : native3View.lookup (770,1729,4,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1729,4,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def boxR13RRL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (770,1729,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR14L : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (770,1729,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR15LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR15LLL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR15LLL : native3View.lookup (770,1729,5,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1729,5,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR15LLR : native3View.lookup (770,1729,6,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,1729,6,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR15RL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (770,1729,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0770B006
