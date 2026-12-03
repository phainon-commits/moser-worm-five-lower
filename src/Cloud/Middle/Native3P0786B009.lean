import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0786B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(339563412097365133,367860363105478894),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR00LLL : native3View.lookup (786,1579,4,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(786,1579,4,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨17047425089697536,[0, 2, 1, 11, 3, 12, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16580935528113152,[2, 1, 11, 3, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38429233420117248,[2, 1, 11, 3, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨17047425089697536,[0, 2, 1, 11, 3, 12, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16580935528113152,[2, 1, 11, 3, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38429233420117248,[2, 1, 11, 3, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨17047425089697536,[0, 2, 1, 11, 3, 12, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16580935528113152,[2, 1, 11, 3, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38429233420117248,[2, 1, 11, 3, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,0) .done .done))

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (786,1579,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (786,1583,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR02LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR02RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR02RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (786,1807,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (786,1948,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (786,1948,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR05RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (786,1954,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def boxR06L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (786,1973,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (786,1974,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (786,1985,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR09RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(0,1076360310941548)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR09RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(0,1076360310941548)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

theorem exactR09RRR : native3View.lookup (786,1985,0,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(786,1985,0,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (786,1985,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨4504122610036224,[1, 11, 8, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨62789542104600832,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨1611413285829632,[1, 11, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨3152516037461248,[5, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,1076360310941548)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨4504122610036224,[1, 11, 8, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨62789542104600832,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨1611413285829632,[1, 11, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨3152516037461248,[5, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (786,1994,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (786,2014,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (786,2014,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR13LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR13LRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

theorem exactR13LRR : native3View.lookup (786,2014,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(786,2014,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (786,2014,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

theorem exactR14LRL : native3View.lookup (786,2014,1,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(786,2014,1,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

theorem exactR14LRR : native3View.lookup (786,2014,2,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(786,2014,2,0),boxR14LRR,exactR14LRR,hit⟩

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

def boxR14R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (786,2014,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR15LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,4305441243766194)]

theorem exactR15LLL : native3View.lookup (786,2014,3,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(786,2014,3,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,4305441243766194)]

theorem exactR15LLR : native3View.lookup (786,2014,4,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(786,2014,4,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR15RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,4305441243766194)]

theorem exactR15RLL : native3View.lookup (786,2014,5,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(786,2014,5,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,4305441243766194)]

theorem exactR15RLR : native3View.lookup (786,2014,6,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(786,2014,6,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(2719696793371278,4079545190056917),(0,4305441243766194)]

def boxR15RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(2719696793371278,4079545190056917),(0,4305441243766194)]

theorem exactR15RRL : native3View.lookup (786,2014,7,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(786,2014,7,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(2719696793371278,4079545190056917),(0,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (786,2014,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0786B009
