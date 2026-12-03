import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (0,3) .done .done))))) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR00RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR00RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

theorem exactR00RRL : native3View.lookup (768,5108,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5108,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

theorem exactR00RRR : native3View.lookup (768,5108,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5108,1,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,5108,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR01RLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

theorem exactR01RLR : native3View.lookup (768,5108,2,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5108,2,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR01RRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

theorem exactR01RRL : native3View.lookup (768,5108,3,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5108,3,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,5108,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR02LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR02LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

theorem exactR02LRL : native3View.lookup (768,5108,4,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5108,4,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

theorem exactR02LRR : native3View.lookup (768,5108,5,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5108,5,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR02RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR02RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 12, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 12, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,5108,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 12, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 12, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,5108,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

theorem exactR04LLR : native3View.lookup (768,5109,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5109,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (768,5109,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5109,1,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,5109,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 12, 0]⟩,(.rotate 4 .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (768,5109,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR06L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR06LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR06LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR06LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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

def boxR06R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR06RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR06RLL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR06RRL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

theorem exactR06RRR : native3View.lookup (768,5300,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5300,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (768,5300,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR07LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR07LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 12, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) .done .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,5325,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR08L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR08RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (768,5345,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨7919838624559616,[9, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12822621273204224,[7, 1, 8, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨51315134140164096,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨7919838624559616,[9, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12822621273204224,[7, 1, 8, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨51315134140164096,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨7919838624559616,[9, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12822621273204224,[7, 1, 8, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨51315134140164096,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,5360,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647)]

def boxR10L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647)]

def boxR10LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,5363,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR11LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR11LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR11LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR11RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR11RLL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR11RRL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (768,5375,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5375,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,5375,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,68384298269608258),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR12L : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR12LL : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,68384298269608258),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,5375,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR13L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR13RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done))

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,5384,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR14L : Box := [(68384298269608258,70742377520284405),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def boxR14LL : Box := [(68384298269608258,70742377520284405),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(68384298269608258,70742377520284405),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(68384298269608258,70742377520284405),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,5384,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR15LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR15LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR15RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR15RLL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR15RRL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,5389,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B023
