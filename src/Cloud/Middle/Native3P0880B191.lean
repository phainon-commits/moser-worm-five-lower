import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B191
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,22514,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR01LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR01LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨34561204024854784,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨19837282711538688,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17659107301534464,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

theorem exactR01LRR : native3View.lookup (880,22515,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22515,0,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨34561204024854784,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨19837282711538688,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17659107301534464,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,22515,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR02LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨34561204024854784,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨19837282711538688,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17659107301534464,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

theorem exactR02LLR : native3View.lookup (880,22515,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22515,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨34561204024854784,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨19837282711538688,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17659107301534464,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,22515,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR03LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR03LRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,22580,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR04LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR04LRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,22581,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-1076360310941549,0)]

theorem exactR05RRL : native3View.lookup (880,22584,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22584,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,22584,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR06L : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR06LL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR06LLL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-1076360310941549,0)]

theorem exactR06LLL : native3View.lookup (880,22584,1,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22584,1,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR06LRL : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR06RL : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,22584,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,15917034942063990),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6119317785085375),(-1076360310941549,0)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,15917034942063990),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,6119317785085375),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,15917034942063990),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,6119317785085375),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,22607,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,15917034942063990),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,22620,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨6592733586402304,[7, 11, 8, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨774928089584640,[7, 11, 8, 4, 0, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨30946859932414464,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨11365449559330560,[7, 10, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20695441321065216,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨1682181549130752,[7, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,22649,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,22651,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,22661,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR12LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR12LLL : native3View.lookup (880,22661,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22661,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR12LLR : native3View.lookup (880,22661,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22661,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR12LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR12LRR : native3View.lookup (880,22661,2,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22661,2,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,22661,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,22661,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,1) (.branch (2,0) (.branch (0,3) .done (.branch (2,3) .done .done)) .done) .done))) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,22661,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR15LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,0)]

theorem exactR15LLL : native3View.lookup (880,22662,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22662,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,0)]

theorem exactR15LLR : native3View.lookup (880,22662,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,22662,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,22662,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B191
