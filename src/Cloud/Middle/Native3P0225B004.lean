import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0225B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def boxR00RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR00RLL : native3View.lookup (225,281,13,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,281,13,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR00RLR : native3View.lookup (225,281,14,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,281,14,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR00RRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR00RRL : native3View.lookup (225,281,15,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,281,15,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR00RRR : native3View.lookup (225,281,16,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,281,16,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (225,281,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR01LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR01LRL : native3View.lookup (225,284,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,284,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (225,284,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR02LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR02LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 10, 11]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (225,284,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR03LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR03LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR03LRL : native3View.lookup (225,284,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,284,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR03LRR : native3View.lookup (225,284,2,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,284,2,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (225,284,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR04LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR04LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR04LRL : native3View.lookup (225,284,3,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,284,3,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR04LRR : native3View.lookup (225,284,4,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,284,4,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (225,284,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR05LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR05LRL : native3View.lookup (225,284,5,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,284,5,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR05LRR : native3View.lookup (225,284,6,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,284,6,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (225,284,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR06LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR06LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR06LRR : native3View.lookup (225,284,7,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,284,7,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (225,284,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR07L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR07LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 5, 1, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 5, 1, 7, 10]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (225,289,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 5, 1, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (225,289,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 10, 11]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 9, 1, 10, 11]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (1,0) .done .done)))))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (225,289,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 5, 12, 1, 7, 10]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) .done .done))

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (225,289,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 5, 12, 1, 7, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR11RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 5, 1, 7, 10]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR11RLR : native3View.lookup (225,289,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,289,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (225,289,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR12L : Box := [(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨5156349166004992,[2, 1, 7, 0]⟩,.terminal⟩,⟨⟨21150861706758400,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨45750383165164544,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 10]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,1) (.branch (2,0) .done (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done))) .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (225,290,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13L : Box := [(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨5156349166004992,[2, 1, 7, 0]⟩,.terminal⟩,⟨⟨21150861706758400,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨45750383165164544,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 9, 1, 10, 11]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (1,0) .done .done)))))

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (225,290,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14L : Box := [(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨5156349166004992,[2, 1, 7, 0]⟩,.terminal⟩,⟨⟨21150861706758400,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨45750383165164544,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14RL : Box := [(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR14RLL : Box := [(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨5156349166004992,[2, 1, 7, 0]⟩,.terminal⟩,⟨⟨21150861706758400,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨45750383165164544,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR14RLR : native3View.lookup (225,290,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,290,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) .done .done))

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (225,290,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def boxR15L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def boxR15LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def boxR15LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 12, 9, 1, 3, 4, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

theorem exactR15LLR : native3View.lookup (225,291,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,291,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def boxR15RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 9, 1, 3, 4, 10, 0]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (225,291,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0225B004
