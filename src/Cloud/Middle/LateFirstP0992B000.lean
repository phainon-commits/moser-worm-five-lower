import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0992B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-10763603109415486)]

def boxR00RLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-11839963420357035)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-11839963420357035,-10763603109415486)]

def boxR00RLRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-11839963420357035,-10763603109415486)]

def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := by decide +kernel

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit

def boxR00RLRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-11839963420357035,-10763603109415486)]

def ruleR00RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRR : EfficientHigh.check ruleR00RLRR boxR00RLRR = true := by decide +kernel

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRR boxR00RLRR).symm.trans geometryR00RLRR) hit

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 4 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR00RRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938)]

def boxR00RRLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938)]

def ruleR00RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR00RRLL : EfficientHigh.check ruleR00RRLL boxR00RRLL = true := by decide +kernel

theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLL boxR00RRLL).symm.trans geometryR00RRLL) hit

def boxR00RRLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938)]

def ruleR00RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLR : EfficientHigh.check ruleR00RRLR boxR00RRLR = true := by decide +kernel

theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLR boxR00RRLR).symm.trans geometryR00RRLR) hit

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 4 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right

def boxR00RRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-9687242798473938,-8610882487532389)]

def boxR00RRRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-9687242798473938,-8610882487532389)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 3, 10]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-9687242798473938,-8610882487532389)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 4 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (992,29,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(183930181552739446,191004419304767886),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 11, 0, 12, 9, 1]⟩,(.cut 3 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(191004419304767886,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(191004419304767886,194541538180782106),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 11, 0, 12, 9, 1]⟩,(.cut 3 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def boxR01RRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(194541538180782106,196310097618789216),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 11, 0, 12, 9, 1]⟩,(.cut 3 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def boxR01RRRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def boxR01RRRLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583)]

def ruleR01RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 9, 1, 3, 8, 5, 10]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLL : EfficientHigh.check ruleR01RRRLL boxR01RRRLL = true := by decide +kernel

theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLL boxR01RRRLL).symm.trans geometryR01RRRLL) hit

def boxR01RRRLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR01RRRLRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-12916323731298583,-10763603109415486)]

def ruleR01RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01RRRLRL : EfficientHigh.check ruleR01RRRLRL boxR01RRRLRL = true := by decide +kernel

theorem areaR01RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRL boxR01RRRLRL).symm.trans geometryR01RRRLRL) hit

def boxR01RRRLRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR01RRRLRRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938)]

def boxR01RRRLRRLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938)]

def ruleR01RRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR01RRRLRRLL : EfficientHigh.check ruleR01RRRLRRLL boxR01RRRLRRLL = true := by decide +kernel

theorem areaR01RRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRRLL boxR01RRRLRRLL).symm.trans geometryR01RRRLRRLL) hit

def boxR01RRRLRRLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938)]

def ruleR01RRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 9, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR01RRRLRRLR : EfficientHigh.check ruleR01RRRLRRLR boxR01RRRLRRLR = true := by decide +kernel

theorem areaR01RRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRRLR boxR01RRRLRRLR).symm.trans geometryR01RRRLRRLR) hit

theorem areaR01RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLRRL 4 hit with left | right
  · exact areaR01RRRLRRLL p w left
  · exact areaR01RRRLRRLR p w right

def boxR01RRRLRRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-9687242798473938,-8610882487532389)]

def ruleR01RRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR01RRRLRRR : EfficientHigh.check ruleR01RRRLRRR boxR01RRRLRRR = true := by decide +kernel

theorem areaR01RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRRR boxR01RRRLRRR).symm.trans geometryR01RRRLRRR) hit

theorem areaR01RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLRR 8 hit with left | right
  · exact areaR01RRRLRRL p w left
  · exact areaR01RRRLRRR p w right

theorem areaR01RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLR 8 hit with left | right
  · exact areaR01RRRLRL p w left
  · exact areaR01RRRLRR p w right

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRL 8 hit with left | right
  · exact areaR01RRRLL p w left
  · exact areaR01RRRLR p w right

def boxR01RRRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def boxR01RRRRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583)]

def ruleR01RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 9, 1, 3, 8, 5, 10]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRRL : EfficientHigh.check ruleR01RRRRL boxR01RRRRL = true := by decide +kernel

theorem areaR01RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRL boxR01RRRRL).symm.trans geometryR01RRRRL) hit

def boxR01RRRRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389)]

def boxR01RRRRRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-12916323731298583,-10763603109415486)]

def ruleR01RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01RRRRRL : EfficientHigh.check ruleR01RRRRRL boxR01RRRRRL = true := by decide +kernel

theorem areaR01RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRL boxR01RRRRRL).symm.trans geometryR01RRRRRL) hit

def boxR01RRRRRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR01RRRRRRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938)]

def boxR01RRRRRRLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938)]

def ruleR01RRRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR01RRRRRRLL : EfficientHigh.check ruleR01RRRRRRLL boxR01RRRRRRLL = true := by decide +kernel

theorem areaR01RRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRRLL boxR01RRRRRRLL).symm.trans geometryR01RRRRRRLL) hit

def boxR01RRRRRRLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938)]

def ruleR01RRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 9, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR01RRRRRRLR : EfficientHigh.check ruleR01RRRRRRLR boxR01RRRRRRLR = true := by decide +kernel

theorem areaR01RRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRRLR boxR01RRRRRRLR).symm.trans geometryR01RRRRRRLR) hit

theorem areaR01RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRRRL 4 hit with left | right
  · exact areaR01RRRRRRLL p w left
  · exact areaR01RRRRRRLR p w right

def boxR01RRRRRRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-9687242798473938,-8610882487532389)]

def ruleR01RRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR01RRRRRRR : EfficientHigh.check ruleR01RRRRRRR boxR01RRRRRRR = true := by decide +kernel

theorem areaR01RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRRR boxR01RRRRRRR).symm.trans geometryR01RRRRRRR) hit

theorem areaR01RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRRR 8 hit with left | right
  · exact areaR01RRRRRRL p w left
  · exact areaR01RRRRRRR p w right

theorem areaR01RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRR 8 hit with left | right
  · exact areaR01RRRRRL p w left
  · exact areaR01RRRRRR p w right

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRR 8 hit with left | right
  · exact areaR01RRRRL p w left
  · exact areaR01RRRRR p w right

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 5 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (992,29,12,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(183930181552739446,191004419304767886),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR02RL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(191004419304767886,194541538180782106),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR02RRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(194541538180782106,196310097618789216),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR02RRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def boxR02RRRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]

def ruleR02RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 9, 1, 8, 10, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done .done) .done)

theorem geometryR02RRRLL : EfficientHigh.check ruleR02RRRLL boxR02RRRLL = true := by decide +kernel

theorem areaR02RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLL boxR02RRRLL).symm.trans geometryR02RRRLL) hit

def boxR02RRRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

def boxR02RRRLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486)]

def boxR02RRRLRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-12916323731298583,-11839963420357035)]

def ruleR02RRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 9, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)

theorem geometryR02RRRLRLL : EfficientHigh.check ruleR02RRRLRLL boxR02RRRLRLL = true := by decide +kernel

theorem areaR02RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRLL boxR02RRRLRLL).symm.trans geometryR02RRRLRLL) hit

def boxR02RRRLRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-11839963420357035,-10763603109415486)]

def ruleR02RRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 9, 1, 8, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,0) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))) .done)

theorem geometryR02RRRLRLR : EfficientHigh.check ruleR02RRRLRLR boxR02RRRLRLR = true := by decide +kernel

theorem areaR02RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRLR boxR02RRRLRLR).symm.trans geometryR02RRRLRLR) hit

theorem areaR02RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLRL 8 hit with left | right
  · exact areaR02RRRLRLL p w left
  · exact areaR02RRRLRLR p w right

def boxR02RRRLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389)]

def boxR02RRRLRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-10763603109415486,-9687242798473938)]

def ruleR02RRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 9, 1, 8, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,0) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))) .done)

theorem geometryR02RRRLRRL : EfficientHigh.check ruleR02RRRLRRL boxR02RRRLRRL = true := by decide +kernel

theorem areaR02RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRRL boxR02RRRLRRL).symm.trans geometryR02RRRLRRL) hit

def boxR02RRRLRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389)]

def ruleR02RRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 9, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,0) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))) .done)

theorem geometryR02RRRLRRR : EfficientHigh.check ruleR02RRRLRRR boxR02RRRLRRR = true := by decide +kernel

theorem areaR02RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRRR boxR02RRRLRRR).symm.trans geometryR02RRRLRRR) hit

theorem areaR02RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLRR 8 hit with left | right
  · exact areaR02RRRLRRL p w left
  · exact areaR02RRRLRRR p w right

theorem areaR02RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLR 8 hit with left | right
  · exact areaR02RRRLRL p w left
  · exact areaR02RRRLRR p w right

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRL 8 hit with left | right
  · exact areaR02RRRLL p w left
  · exact areaR02RRRLR p w right

def boxR02RRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def ruleR02RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 4, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (0,0) .done (.branch (0,3) .done .done))

theorem geometryR02RRRR : EfficientHigh.check ruleR02RRRR boxR02RRRR = true := by decide +kernel

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRR boxR02RRRR).symm.trans geometryR02RRRR) hit

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 7 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (992,44,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(183930181552739446,191004419304767886),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR03RL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(191004419304767886,194541538180782106),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR03RRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(194541538180782106,196310097618789216),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR03RRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR03RRRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR03RRRLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292)]

def boxR03RRRLLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-7534522176590841)]

def boxR03RRRLLLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-7534522176590841)]

def ruleR03RRRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 7, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done)) .done)

theorem geometryR03RRRLLLLL : EfficientHigh.check ruleR03RRRLLLLL boxR03RRRLLLLL = true := by decide +kernel

theorem areaR03RRRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLLLL boxR03RRRLLLLL).symm.trans geometryR03RRRLLLLL) hit

def boxR03RRRLLLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-7534522176590841)]

def ruleR03RRRLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 7, 1, 8, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR03RRRLLLLR : EfficientHigh.check ruleR03RRRLLLLR boxR03RRRLLLLR = true := by decide +kernel

theorem areaR03RRRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLLLR boxR03RRRLLLLR).symm.trans geometryR03RRRLLLLR) hit

theorem areaR03RRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRLLLL 3 hit with left | right
  · exact areaR03RRRLLLLL p w left
  · exact areaR03RRRLLLLR p w right

def boxR03RRRLLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-7534522176590841,-6458161865649292)]

def boxR03RRRLLLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-7534522176590841,-6458161865649292)]

def ruleR03RRRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 7, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRLLLRL : EfficientHigh.check ruleR03RRRLLLRL boxR03RRRLLLRL = true := by decide +kernel

theorem areaR03RRRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLLRL boxR03RRRLLLRL).symm.trans geometryR03RRRLLLRL) hit

def boxR03RRRLLLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-7534522176590841,-6458161865649292)]

def boxR03RRRLLLRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292)]

def ruleR03RRRLLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 12, 7, 1, 8, 10]⟩,.terminal⟩] .done

theorem geometryR03RRRLLLRRL : EfficientHigh.check ruleR03RRRLLLRRL boxR03RRRLLLRRL = true := by decide +kernel

theorem areaR03RRRLLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLLRRL boxR03RRRLLLRRL).symm.trans geometryR03RRRLLLRRL) hit

def boxR03RRRLLLRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292)]

def boxR03RRRLLLRRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292)]

def ruleR03RRRLLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 12, 7, 1, 8, 10]⟩,.terminal⟩] .done

theorem geometryR03RRRLLLRRRL : EfficientHigh.check ruleR03RRRLLLRRRL boxR03RRRLLLRRRL = true := by decide +kernel

theorem areaR03RRRLLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLLRRRL boxR03RRRLLLRRRL).symm.trans geometryR03RRRLLLRRRL) hit

def boxR03RRRLLLRRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292)]

def boxR03RRRLLLRRRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-6799241983428197,-6119317785085377),(-7534522176590841,-6458161865649292)]

def ruleR03RRRLLLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 7, 1, 8, 10, 11]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR03RRRLLLRRRRL : EfficientHigh.check ruleR03RRRLLLRRRRL boxR03RRRLLLRRRRL = true := by decide +kernel

theorem areaR03RRRLLLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLLRRRRL boxR03RRRLLLRRRRL).symm.trans geometryR03RRRLLLRRRRL) hit

def boxR03RRRLLLRRRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292)]

def boxR03RRRLLLRRRRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292)]

def boxR03RRRLLLRRRRRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-7534522176590841,-6996342021120067)]

def boxR03RRRLLLRRRRRLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-7534522176590841,-6996342021120067)]

def ruleR03RRRLLLRRRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 7, 1, 8, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RRRLLLRRRRRLLL : EfficientHigh.check ruleR03RRRLLLRRRRRLLL boxR03RRRLLLRRRRRLLL = true := by decide +kernel

theorem areaR03RRRLLLRRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLLRRRRRLLL boxR03RRRLLLRRRRRLLL).symm.trans geometryR03RRRLLLRRRRRLLL) hit

def boxR03RRRLLLRRRRRLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-7534522176590841,-6996342021120067)]

def ruleR03RRRLLLRRRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 7, 1, 8, 4, 10, 11]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03RRRLLLRRRRRLLR : EfficientHigh.check ruleR03RRRLLLRRRRRLLR boxR03RRRLLLRRRRRLLR = true := by decide +kernel

theorem areaR03RRRLLLRRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLLRRRRRLLR boxR03RRRLLLRRRRRLLR).symm.trans geometryR03RRRLLLRRRRRLLR) hit

theorem areaR03RRRLLLRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRLLLRRRRRLL 4 hit with left | right
  · exact areaR03RRRLLLRRRRRLLL p w left
  · exact areaR03RRRLLLRRRRRLLR p w right

def boxR03RRRLLLRRRRRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-6996342021120067,-6458161865649292)]

def boxR03RRRLLLRRRRRLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-6996342021120067,-6458161865649292)]

def ruleR03RRRLLLRRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 7, 1, 8, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RRRLLLRRRRRLRL : EfficientHigh.check ruleR03RRRLLLRRRRRLRL boxR03RRRLLLRRRRRLRL = true := by decide +kernel

theorem areaR03RRRLLLRRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLLRRRRRLRL boxR03RRRLLLRRRRRLRL).symm.trans geometryR03RRRLLLRRRRRLRL) hit

def boxR03RRRLLLRRRRRLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-6996342021120067,-6458161865649292)]

def ruleR03RRRLLLRRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 7, 1, 8, 4, 10, 11]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03RRRLLLRRRRRLRR : EfficientHigh.check ruleR03RRRLLLRRRRRLRR boxR03RRRLLLRRRRRLRR = true := by decide +kernel

theorem areaR03RRRLLLRRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLLRRRRRLRR boxR03RRRLLLRRRRRLRR).symm.trans geometryR03RRRLLLRRRRRLRR) hit

theorem areaR03RRRLLLRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRLLLRRRRRLR 4 hit with left | right
  · exact areaR03RRRLLLRRRRRLRL p w left
  · exact areaR03RRRLLLRRRRRLRR p w right

theorem areaR03RRRLLLRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRLLLRRRRRL 8 hit with left | right
  · exact areaR03RRRLLLRRRRRLL p w left
  · exact areaR03RRRLLLRRRRRLR p w right

def boxR03RRRLLLRRRRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292)]

def ruleR03RRRLLLRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 7, 1, 8, 10, 11]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03RRRLLLRRRRRR : EfficientHigh.check ruleR03RRRLLLRRRRRR boxR03RRRLLLRRRRRR = true := by decide +kernel

theorem areaR03RRRLLLRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLLRRRRRR boxR03RRRLLLRRRRRR).symm.trans geometryR03RRRLLLRRRRRR) hit

theorem areaR03RRRLLLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRLLLRRRRR 5 hit with left | right
  · exact areaR03RRRLLLRRRRRL p w left
  · exact areaR03RRRLLLRRRRRR p w right

theorem areaR03RRRLLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRLLLRRRR 7 hit with left | right
  · exact areaR03RRRLLLRRRRL p w left
  · exact areaR03RRRLLLRRRRR p w right

theorem areaR03RRRLLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRLLLRRR 7 hit with left | right
  · exact areaR03RRRLLLRRRL p w left
  · exact areaR03RRRLLLRRRR p w right

theorem areaR03RRRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRLLLRR 7 hit with left | right
  · exact areaR03RRRLLLRRL p w left
  · exact areaR03RRRLLLRRR p w right

theorem areaR03RRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRLLLR 3 hit with left | right
  · exact areaR03RRRLLLRL p w left
  · exact areaR03RRRLLLRR p w right

theorem areaR03RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRLLL 8 hit with left | right
  · exact areaR03RRRLLLL p w left
  · exact areaR03RRRLLLR p w right

def boxR03RRRLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03RRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 7, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRLLR : EfficientHigh.check ruleR03RRRLLR boxR03RRRLLR = true := by decide +kernel

theorem areaR03RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLR boxR03RRRLLR).symm.trans geometryR03RRRLLR) hit

theorem areaR03RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRLL 8 hit with left | right
  · exact areaR03RRRLLL p w left
  · exact areaR03RRRLLR p w right

def boxR03RRRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR03RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RRRLR : EfficientHigh.check ruleR03RRRLR boxR03RRRLR = true := by decide +kernel

theorem areaR03RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLR boxR03RRRLR).symm.trans geometryR03RRRLR) hit

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRL 8 hit with left | right
  · exact areaR03RRRLL p w left
  · exact areaR03RRRLR p w right

def boxR03RRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03RRRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR03RRRRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292)]

def boxR03RRRRLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-7534522176590841)]

def boxR03RRRRLLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-7534522176590841)]

def ruleR03RRRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 5, 10, 11]⟩,(.cut 1 6 true (.side 12 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR03RRRRLLLL : EfficientHigh.check ruleR03RRRRLLLL boxR03RRRRLLLL = true := by decide +kernel

theorem areaR03RRRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLLL boxR03RRRRLLLL).symm.trans geometryR03RRRRLLLL) hit

def boxR03RRRRLLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-7534522176590841)]

def boxR03RRRRLLLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841)]

def boxR03RRRRLLLRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841)]

def boxR03RRRRLLLRLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841)]

def ruleR03RRRRLLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 3 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03RRRRLLLRLLL : EfficientHigh.check ruleR03RRRRLLLRLLL boxR03RRRRLLLRLLL = true := by decide +kernel

theorem areaR03RRRRLLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLLRLLL boxR03RRRRLLLRLLL).symm.trans geometryR03RRRRLLLRLLL) hit

def boxR03RRRRLLLRLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841)]

def ruleR03RRRRLLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 7, 1, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 3 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03RRRRLLLRLLR : EfficientHigh.check ruleR03RRRRLLLRLLR boxR03RRRRLLLRLLR = true := by decide +kernel

theorem areaR03RRRRLLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLLRLLR boxR03RRRRLLLRLLR).symm.trans geometryR03RRRRLLLRLLR) hit

theorem areaR03RRRRLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLLLRLL 5 hit with left | right
  · exact areaR03RRRRLLLRLLL p w left
  · exact areaR03RRRRLLLRLLR p w right

def boxR03RRRRLLLRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841)]

def boxR03RRRRLLLRLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841)]

def ruleR03RRRRLLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 3 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03RRRRLLLRLRL : EfficientHigh.check ruleR03RRRRLLLRLRL boxR03RRRRLLLRLRL = true := by decide +kernel

theorem areaR03RRRRLLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLLRLRL boxR03RRRRLLLRLRL).symm.trans geometryR03RRRRLLLRLRL) hit

def boxR03RRRRLLLRLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841)]

def ruleR03RRRRLLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 7, 1, 8, 5, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 3 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR03RRRRLLLRLRR : EfficientHigh.check ruleR03RRRRLLLRLRR boxR03RRRRLLLRLRR = true := by decide +kernel

theorem areaR03RRRRLLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLLRLRR boxR03RRRRLLLRLRR).symm.trans geometryR03RRRRLLLRLRR) hit

theorem areaR03RRRRLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLLLRLR 5 hit with left | right
  · exact areaR03RRRRLLLRLRL p w left
  · exact areaR03RRRRLLLRLRR p w right

theorem areaR03RRRRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLLLRL 7 hit with left | right
  · exact areaR03RRRRLLLRLL p w left
  · exact areaR03RRRRLLLRLR p w right

def boxR03RRRRLLLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-7534522176590841)]

def boxR03RRRRLLLRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841)]

def boxR03RRRRLLLRRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841)]

def ruleR03RRRRLLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 4, 10, 11]⟩,(.cut 1 6 true (.side 12 true) (.cut 1 4 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RRRRLLLRRLL : EfficientHigh.check ruleR03RRRRLLLRRLL boxR03RRRRLLLRRLL = true := by decide +kernel

theorem areaR03RRRRLLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLLRRLL boxR03RRRRLLLRRLL).symm.trans geometryR03RRRRLLLRRLL) hit

def boxR03RRRRLLLRRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841)]

def ruleR03RRRRLLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 7, 1, 8, 5, 10, 11]⟩,(.cut 2 7 true (.side 9 true) (.cut 3 5 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR03RRRRLLLRRLR : EfficientHigh.check ruleR03RRRRLLLRRLR boxR03RRRRLLLRRLR = true := by decide +kernel

theorem areaR03RRRRLLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLLRRLR boxR03RRRRLLLRRLR).symm.trans geometryR03RRRRLLLRRLR) hit

theorem areaR03RRRRLLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLLLRRL 5 hit with left | right
  · exact areaR03RRRRLLLRRLL p w left
  · exact areaR03RRRRLLLRRLR p w right

def boxR03RRRRLLLRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-1359848396685640,0),(-8610882487532389,-7534522176590841)]

def ruleR03RRRRLLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRRLLLRRR : EfficientHigh.check ruleR03RRRRLLLRRR boxR03RRRRLLLRRR = true := by decide +kernel

theorem areaR03RRRRLLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLLRRR boxR03RRRRLLLRRR).symm.trans geometryR03RRRRLLLRRR) hit

theorem areaR03RRRRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLLLRR 7 hit with left | right
  · exact areaR03RRRRLLLRRL p w left
  · exact areaR03RRRRLLLRRR p w right

theorem areaR03RRRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLLLR 7 hit with left | right
  · exact areaR03RRRRLLLRL p w left
  · exact areaR03RRRRLLLRR p w right

theorem areaR03RRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLLL 3 hit with left | right
  · exact areaR03RRRRLLLL p w left
  · exact areaR03RRRRLLLR p w right

def boxR03RRRRLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-7534522176590841,-6458161865649292)]

def boxR03RRRRLLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-7534522176590841,-6458161865649292)]

def ruleR03RRRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 7, 1, 8, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RRRRLLRL : EfficientHigh.check ruleR03RRRRLLRL boxR03RRRRLLRL = true := by decide +kernel

theorem areaR03RRRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLRL boxR03RRRRLLRL).symm.trans geometryR03RRRRLLRL) hit

def boxR03RRRRLLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-7534522176590841,-6458161865649292)]

def boxR03RRRRLLRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292)]

def boxR03RRRRLLRRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292)]

def boxR03RRRRLLRRLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292)]

def boxR03RRRRLLRRLLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292)]

def ruleR03RRRRLLRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 10, 11]⟩,.terminal⟩] .done

theorem geometryR03RRRRLLRRLLLL : EfficientHigh.check ruleR03RRRRLLRRLLLL boxR03RRRRLLRRLLLL = true := by decide +kernel

theorem areaR03RRRRLLRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLRRLLLL boxR03RRRRLLRRLLLL).symm.trans geometryR03RRRRLLRRLLLL) hit

def boxR03RRRRLLRRLLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292)]

def ruleR03RRRRLLRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 4, 10, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RRRRLLRRLLLR : EfficientHigh.check ruleR03RRRRLLRRLLLR boxR03RRRRLLRRLLLR = true := by decide +kernel

theorem areaR03RRRRLLRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLRRLLLR boxR03RRRRLLRRLLLR).symm.trans geometryR03RRRRLLRRLLLR) hit

theorem areaR03RRRRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLLRRLLL 4 hit with left | right
  · exact areaR03RRRRLLRRLLLL p w left
  · exact areaR03RRRRLLRRLLLR p w right

def boxR03RRRRLLRRLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292)]

def ruleR03RRRRLLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 7, 1, 8, 10, 11]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03RRRRLLRRLLR : EfficientHigh.check ruleR03RRRRLLRRLLR boxR03RRRRLLRRLLR = true := by decide +kernel

theorem areaR03RRRRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLRRLLR boxR03RRRRLLRRLLR).symm.trans geometryR03RRRRLLRRLLR) hit

theorem areaR03RRRRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLLRRLL 5 hit with left | right
  · exact areaR03RRRRLLRRLLL p w left
  · exact areaR03RRRRLLRRLLR p w right

def boxR03RRRRLLRRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292)]

def ruleR03RRRRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 10, 11]⟩,(.rotate 7 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (0,0) .done (.branch (1,0) .done .done)) .done)) .done)

theorem geometryR03RRRRLLRRLR : EfficientHigh.check ruleR03RRRRLLRRLR boxR03RRRRLLRRLR = true := by decide +kernel

theorem areaR03RRRRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLRRLR boxR03RRRRLLRRLR).symm.trans geometryR03RRRRLLRRLR) hit

theorem areaR03RRRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLLRRL 7 hit with left | right
  · exact areaR03RRRRLLRRLL p w left
  · exact areaR03RRRRLLRRLR p w right

def boxR03RRRRLLRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-2719696793371279,0),(-7534522176590841,-6458161865649292)]

def ruleR03RRRRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRRLLRRR : EfficientHigh.check ruleR03RRRRLLRRR boxR03RRRRLLRRR = true := by decide +kernel

theorem areaR03RRRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLLRRR boxR03RRRRLLRRR).symm.trans geometryR03RRRRLLRRR) hit

theorem areaR03RRRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLLRR 7 hit with left | right
  · exact areaR03RRRRLLRRL p w left
  · exact areaR03RRRRLLRRR p w right

theorem areaR03RRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLLR 3 hit with left | right
  · exact areaR03RRRRLLRL p w left
  · exact areaR03RRRRLLRR p w right

theorem areaR03RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLL 8 hit with left | right
  · exact areaR03RRRRLLL p w left
  · exact areaR03RRRRLLR p w right

def boxR03RRRRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195)]

def boxR03RRRRLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-6458161865649292,-5381801554707744)]

def ruleR03RRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR03RRRRLRL : EfficientHigh.check ruleR03RRRRLRL boxR03RRRRLRL = true := by decide +kernel

theorem areaR03RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLRL boxR03RRRRLRL).symm.trans geometryR03RRRRLRL) hit

def boxR03RRRRLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-5381801554707744,-4305441243766195)]

def ruleR03RRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 7, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRRLRR : EfficientHigh.check ruleR03RRRRLRR boxR03RRRRLRR = true := by decide +kernel

theorem areaR03RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLRR boxR03RRRRLRR).symm.trans geometryR03RRRRLRR) hit

theorem areaR03RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRLR 8 hit with left | right
  · exact areaR03RRRRLRL p w left
  · exact areaR03RRRRLRR p w right

theorem areaR03RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRL 8 hit with left | right
  · exact areaR03RRRRLL p w left
  · exact areaR03RRRRLR p w right

def boxR03RRRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR03RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 10, 11]⟩,.terminal⟩] .done

theorem geometryR03RRRRR : EfficientHigh.check ruleR03RRRRR boxR03RRRRR = true := by decide +kernel

theorem areaR03RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRR boxR03RRRRR).symm.trans geometryR03RRRRR) hit

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRR 8 hit with left | right
  · exact areaR03RRRRL p w left
  · exact areaR03RRRRR p w right

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 7 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (992,44,7,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(183930181552739446,191004419304767886),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR04RL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(191004419304767886,194541538180782106),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR04RRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(194541538180782106,196310097618789216),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR04RRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def boxR04RRRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]

def boxR04RRRLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-15069044353181680)]

def ruleR04RRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 9, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04RRRLLL : EfficientHigh.check ruleR04RRRLLL boxR04RRRLLL = true := by decide +kernel

theorem areaR04RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLLL boxR04RRRLLL).symm.trans geometryR04RRRLLL) hit

def boxR04RRRLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583)]

def boxR04RRRLLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-15069044353181680,-13992684042240132)]

def ruleR04RRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 9, 1, 8, 5, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR04RRRLLRL : EfficientHigh.check ruleR04RRRLLRL boxR04RRRLLRL = true := by decide +kernel

theorem areaR04RRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLLRL boxR04RRRLLRL).symm.trans geometryR04RRRLLRL) hit

def boxR04RRRLLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-13992684042240132,-12916323731298583)]

def ruleR04RRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 9, 3, 1, 8, 5, 10, 0]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR04RRRLLRR : EfficientHigh.check ruleR04RRRLLRR boxR04RRRLLRR = true := by decide +kernel

theorem areaR04RRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLLRR boxR04RRRLLRR).symm.trans geometryR04RRRLLRR) hit

theorem areaR04RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLLR 8 hit with left | right
  · exact areaR04RRRLLRL p w left
  · exact areaR04RRRLLRR p w right

theorem areaR04RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLL 8 hit with left | right
  · exact areaR04RRRLLL p w left
  · exact areaR04RRRLLR p w right

def boxR04RRRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

def boxR04RRRLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486)]

def boxR04RRRLRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-12916323731298583,-11839963420357035)]

def ruleR04RRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 9, 3, 8, 5, 10]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done)

theorem geometryR04RRRLRLL : EfficientHigh.check ruleR04RRRLRLL boxR04RRRLRLL = true := by decide +kernel

theorem areaR04RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLL boxR04RRRLRLL).symm.trans geometryR04RRRLRLL) hit

def boxR04RRRLRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-11839963420357035,-10763603109415486)]

def ruleR04RRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR04RRRLRLRL : EfficientHigh.check ruleR04RRRLRLRL boxR04RRRLRLRL = true := by decide +kernel

theorem areaR04RRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRL boxR04RRRLRLRL).symm.trans geometryR04RRRLRLRL) hit

def boxR04RRRLRLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486)]

def ruleR04RRRLRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 8, 5, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR04RRRLRLRRLL : EfficientHigh.check ruleR04RRRLRLRRLL boxR04RRRLRLRRLL = true := by decide +kernel

theorem areaR04RRRLRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRLL boxR04RRRLRLRRLL).symm.trans geometryR04RRRLRLRRLL) hit

def boxR04RRRLRLRRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRRLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRRLRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486)]

def ruleR04RRRLRLRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 3, 1, 8, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLRLRRLRLL : EfficientHigh.check ruleR04RRRLRLRRLRLL boxR04RRRLRLRRLRLL = true := by decide +kernel

theorem areaR04RRRLRLRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRLRLL boxR04RRRLRLRRLRLL).symm.trans geometryR04RRRLRLRRLRLL) hit

def boxR04RRRLRLRRLRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486)]

def ruleR04RRRLRLRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLRLRRLRLR : EfficientHigh.check ruleR04RRRLRLRRLRLR boxR04RRRLRLRRLRLR = true := by decide +kernel

theorem areaR04RRRLRLRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRLRLR boxR04RRRLRLRRLRLR).symm.trans geometryR04RRRLRLRRLRLR) hit

theorem areaR04RRRLRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRLRL 6 hit with left | right
  · exact areaR04RRRLRLRRLRLL p w left
  · exact areaR04RRRLRLRRLRLR p w right

def boxR04RRRLRLRRLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRRLRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486)]

def ruleR04RRRLRLRRLRRL : FullHigh.Rule := .corner [⟨⟨18024679840798464,[1, 10, 11, 0, 12, 9]⟩,.terminal⟩,⟨⟨52222528877797632,[2, 1, 8, 5, 10, 11]⟩,.terminal⟩,⟨⟨1810385319331840,[2, 3, 8, 5, 10, 11]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR04RRRLRLRRLRRL : EfficientHigh.check ruleR04RRRLRLRRLRRL boxR04RRRLRLRRLRRL = true := by decide +kernel

theorem areaR04RRRLRLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRLRRL boxR04RRRLRLRRLRRL).symm.trans geometryR04RRRLRLRRLRRL) hit

def boxR04RRRLRLRRLRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-4305441243766195,0),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486)]

def ruleR04RRRLRLRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLRLRRLRRR : EfficientHigh.check ruleR04RRRLRLRRLRRR boxR04RRRLRLRRLRRR = true := by decide +kernel

theorem areaR04RRRLRLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRLRRR boxR04RRRLRLRRLRRR).symm.trans geometryR04RRRLRLRRLRRR) hit

theorem areaR04RRRLRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRLRR 6 hit with left | right
  · exact areaR04RRRLRLRRLRRL p w left
  · exact areaR04RRRLRLRRLRRR p w right

theorem areaR04RRRLRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRLR 5 hit with left | right
  · exact areaR04RRRLRLRRLRL p w left
  · exact areaR04RRRLRLRRLRR p w right

theorem areaR04RRRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRL 7 hit with left | right
  · exact areaR04RRRLRLRRLL p w left
  · exact areaR04RRRLRLRRLR p w right

def boxR04RRRLRLRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRRRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRRRLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def ruleR04RRRLRLRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 3, 1, 8, 5, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04RRRLRLRRRLLL : EfficientHigh.check ruleR04RRRLRLRRRLLL boxR04RRRLRLRRRLLL = true := by decide +kernel

theorem areaR04RRRLRLRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRRLLL boxR04RRRLRLRRRLLL).symm.trans geometryR04RRRLRLRRRLLL) hit

def boxR04RRRLRLRRRLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def ruleR04RRRLRLRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 3, 1, 8, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLRLRRRLLR : EfficientHigh.check ruleR04RRRLRLRRRLLR boxR04RRRLRLRRRLLR = true := by decide +kernel

theorem areaR04RRRLRLRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRRLLR boxR04RRRLRLRRRLLR).symm.trans geometryR04RRRLRLRRRLLR) hit

theorem areaR04RRRLRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRRLL 6 hit with left | right
  · exact areaR04RRRLRLRRRLLL p w left
  · exact areaR04RRRLRLRRRLLR p w right

def boxR04RRRLRLRRRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def ruleR04RRRLRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR04RRRLRLRRRLR : EfficientHigh.check ruleR04RRRLRLRRRLR boxR04RRRLRLRRRLR = true := by decide +kernel

theorem areaR04RRRLRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRRLR boxR04RRRLRLRRRLR).symm.trans geometryR04RRRLRLRRRLR) hit

theorem areaR04RRRLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRRL 5 hit with left | right
  · exact areaR04RRRLRLRRRLL p w left
  · exact areaR04RRRLRLRRRLR p w right

def boxR04RRRLRLRRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRRRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-6799241983428197,-6119317785085377),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRRRRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0),(-6799241983428197,-6119317785085377),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRRRRLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0),(-6799241983428197,-6119317785085377),(-11839963420357035,-11301783264886261)]

def boxR04RRRLRLRRRRLLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-6799241983428197,-6119317785085377),(-11839963420357035,-11301783264886261)]

def ruleR04RRRLRLRRRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 8, 5, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04RRRLRLRRRRLLLL : EfficientHigh.check ruleR04RRRLRLRRRRLLLL boxR04RRRLRLRRRRLLLL = true := by decide +kernel

theorem areaR04RRRLRLRRRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRRRLLLL boxR04RRRLRLRRRRLLLL).symm.trans geometryR04RRRLRLRRRRLLLL) hit

def boxR04RRRLRLRRRRLLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0),(-6799241983428197,-6119317785085377),(-11839963420357035,-11301783264886261)]

def ruleR04RRRLRLRRRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 8, 5, 10, 11]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLRLRRRRLLLR : EfficientHigh.check ruleR04RRRLRLRRRRLLLR boxR04RRRLRLRRRRLLLR = true := by decide +kernel

theorem areaR04RRRLRLRRRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRRRLLLR boxR04RRRLRLRRRRLLLR).symm.trans geometryR04RRRLRLRRRRLLLR) hit

theorem areaR04RRRLRLRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRRRLLL 6 hit with left | right
  · exact areaR04RRRLRLRRRRLLLL p w left
  · exact areaR04RRRLRLRRRRLLLR p w right

def boxR04RRRLRLRRRRLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0),(-6799241983428197,-6119317785085377),(-11301783264886261,-10763603109415486)]

def boxR04RRRLRLRRRRLLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-6799241983428197,-6119317785085377),(-11301783264886261,-10763603109415486)]

def ruleR04RRRLRLRRRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 8, 5, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR04RRRLRLRRRRLLRL : EfficientHigh.check ruleR04RRRLRLRRRRLLRL boxR04RRRLRLRRRRLLRL = true := by decide +kernel

theorem areaR04RRRLRLRRRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRRRLLRL boxR04RRRLRLRRRRLLRL).symm.trans geometryR04RRRLRLRRRRLLRL) hit

def boxR04RRRLRLRRRRLLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0),(-6799241983428197,-6119317785085377),(-11301783264886261,-10763603109415486)]

def ruleR04RRRLRLRRRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLRLRRRRLLRR : EfficientHigh.check ruleR04RRRLRLRRRRLLRR boxR04RRRLRLRRRRLLRR = true := by decide +kernel

theorem areaR04RRRLRLRRRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRRRLLRR boxR04RRRLRLRRRRLLRR).symm.trans geometryR04RRRLRLRRRRLLRR) hit

theorem areaR04RRRLRLRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRRRLLR 6 hit with left | right
  · exact areaR04RRRLRLRRRRLLRL p w left
  · exact areaR04RRRLRLRRRRLLRR p w right

theorem areaR04RRRLRLRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRRRLL 8 hit with left | right
  · exact areaR04RRRLRLRRRRLLL p w left
  · exact areaR04RRRLRLRRRRLLR p w right

def boxR04RRRLRLRRRRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0),(-6799241983428197,-6119317785085377),(-11839963420357035,-10763603109415486)]

def ruleR04RRRLRLRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5, 10, 11]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR04RRRLRLRRRRLR : EfficientHigh.check ruleR04RRRLRLRRRRLR boxR04RRRLRLRRRRLR = true := by decide +kernel

theorem areaR04RRRLRLRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRRRLR boxR04RRRLRLRRRRLR).symm.trans geometryR04RRRLRLRRRRLR) hit

theorem areaR04RRRLRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRRRL 5 hit with left | right
  · exact areaR04RRRLRLRRRRLL p w left
  · exact areaR04RRRLRLRRRRLR p w right

def boxR04RRRLRLRRRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRRRRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-11839963420357035,-10763603109415486)]

def boxR04RRRLRLRRRRRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-11839963420357035,-11301783264886261)]

def boxR04RRRLRLRRRRRLLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-11839963420357035,-11301783264886261)]

def ruleR04RRRLRLRRRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 8, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLRLRRRRRLLL : EfficientHigh.check ruleR04RRRLRLRRRRRLLL boxR04RRRLRLRRRRRLLL = true := by decide +kernel

theorem areaR04RRRLRLRRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRRRRLLL boxR04RRRLRLRRRRRLLL).symm.trans geometryR04RRRLRLRRRRRLLL) hit

def boxR04RRRLRLRRRRRLLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0),(-6119317785085377,-5439393586742557),(-11839963420357035,-11301783264886261)]

def ruleR04RRRLRLRRRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLRLRRRRRLLR : EfficientHigh.check ruleR04RRRLRLRRRRRLLR boxR04RRRLRLRRRRRLLR = true := by decide +kernel

theorem areaR04RRRLRLRRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRRRRLLR boxR04RRRLRLRRRRRLLR).symm.trans geometryR04RRRLRLRRRRRLLR) hit

theorem areaR04RRRLRLRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRRRRLL 6 hit with left | right
  · exact areaR04RRRLRLRRRRRLLL p w left
  · exact areaR04RRRLRLRRRRRLLR p w right

def boxR04RRRLRLRRRRRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-11301783264886261,-10763603109415486)]

def boxR04RRRLRLRRRRRLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-11301783264886261,-10763603109415486)]

def ruleR04RRRLRLRRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 1, 8, 5, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04RRRLRLRRRRRLRL : EfficientHigh.check ruleR04RRRLRLRRRRRLRL boxR04RRRLRLRRRRRLRL = true := by decide +kernel

theorem areaR04RRRLRLRRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRRRRLRL boxR04RRRLRLRRRRRLRL).symm.trans geometryR04RRRLRLRRRRRLRL) hit

def boxR04RRRLRLRRRRRLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0),(-6119317785085377,-5439393586742557),(-11301783264886261,-10763603109415486)]

def ruleR04RRRLRLRRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLRLRRRRRLRR : EfficientHigh.check ruleR04RRRLRLRRRRRLRR boxR04RRRLRLRRRRRLRR = true := by decide +kernel

theorem areaR04RRRLRLRRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRRRRLRR boxR04RRRLRLRRRRRLRR).symm.trans geometryR04RRRLRLRRRRRLRR) hit

theorem areaR04RRRLRLRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRRRRLR 6 hit with left | right
  · exact areaR04RRRLRLRRRRRLRL p w left
  · exact areaR04RRRLRLRRRRRLRR p w right

theorem areaR04RRRLRLRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRRRRL 8 hit with left | right
  · exact areaR04RRRLRLRRRRRLL p w left
  · exact areaR04RRRLRLRRRRRLR p w right

def boxR04RRRLRLRRRRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0),(-6119317785085377,-5439393586742557),(-11839963420357035,-10763603109415486)]

def ruleR04RRRLRLRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5, 10, 11]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR04RRRLRLRRRRRR : EfficientHigh.check ruleR04RRRLRLRRRRRR boxR04RRRLRLRRRRRR = true := by decide +kernel

theorem areaR04RRRLRLRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRLRRRRRR boxR04RRRLRLRRRRRR).symm.trans geometryR04RRRLRLRRRRRR) hit

theorem areaR04RRRLRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRRRR 5 hit with left | right
  · exact areaR04RRRLRLRRRRRL p w left
  · exact areaR04RRRLRLRRRRRR p w right

theorem areaR04RRRLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRRR 7 hit with left | right
  · exact areaR04RRRLRLRRRRL p w left
  · exact areaR04RRRLRLRRRRR p w right

theorem areaR04RRRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRRR 7 hit with left | right
  · exact areaR04RRRLRLRRRL p w left
  · exact areaR04RRRLRLRRRR p w right

theorem areaR04RRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLRR 7 hit with left | right
  · exact areaR04RRRLRLRRL p w left
  · exact areaR04RRRLRLRRR p w right

theorem areaR04RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRLR 3 hit with left | right
  · exact areaR04RRRLRLRL p w left
  · exact areaR04RRRLRLRR p w right

theorem areaR04RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLRL 8 hit with left | right
  · exact areaR04RRRLRLL p w left
  · exact areaR04RRRLRLR p w right

def boxR04RRRLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389)]

def ruleR04RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR04RRRLRR : EfficientHigh.check ruleR04RRRLRR boxR04RRRLRR = true := by decide +kernel

theorem areaR04RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLRR boxR04RRRLRR).symm.trans geometryR04RRRLRR) hit

theorem areaR04RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLR 8 hit with left | right
  · exact areaR04RRRLRL p w left
  · exact areaR04RRRLRR p w right

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRL 8 hit with left | right
  · exact areaR04RRRLL p w left
  · exact areaR04RRRLR p w right

def boxR04RRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR04RRRRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def boxR04RRRRLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-15069044353181680)]

def ruleR04RRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 3, 1, 8, 5]⟩,(.cut 1 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal)) .terminal)⟩] .done

theorem geometryR04RRRRLL : EfficientHigh.check ruleR04RRRRLL boxR04RRRRLL = true := by decide +kernel

theorem areaR04RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRLL boxR04RRRRLL).symm.trans geometryR04RRRRLL) hit

def boxR04RRRRLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-15069044353181680,-12916323731298583)]

def ruleR04RRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 3, 1, 8, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR04RRRRLR : EfficientHigh.check ruleR04RRRRLR boxR04RRRRLR = true := by decide +kernel

theorem areaR04RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRLR boxR04RRRRLR).symm.trans geometryR04RRRRLR) hit

theorem areaR04RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRL 8 hit with left | right
  · exact areaR04RRRRLL p w left
  · exact areaR04RRRRLR p w right

def boxR04RRRRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR04RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (2,0) (.branch (1,0) .done .done) .done))) .done)

theorem geometryR04RRRRR : EfficientHigh.check ruleR04RRRRR boxR04RRRRR = true := by decide +kernel

theorem areaR04RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRR boxR04RRRRR).symm.trans geometryR04RRRRR) hit

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRR 8 hit with left | right
  · exact areaR04RRRRL p w left
  · exact areaR04RRRRR p w right

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 7 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (992,44,9,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(208690013684838987,212227132560853208),(16318180760227669,19037877553598947),(-11973321850794908,-8610882487532389),(5439393586742556,8159090380113834),(-11829734124307410,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-5981608967479454)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 9, 3, 1, 8, 10]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (992,331,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 9, 1, 3, 4, 10]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) .done .done)))) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

def boxR06RL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486)]

def boxR06RLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-11839963420357035)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨37345723603016960,[9, 1, 4, 10, 11, 6, 12]⟩,.terminal⟩,⟨⟨34711870434910976,[9, 1, 3, 10, 11, 6, 12]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit

def boxR06RLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-11839963420357035,-10763603109415486)]

def boxR06RLRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-11839963420357035,-10763603109415486)]

def boxR06RLRLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-11839963420357035,-10763603109415486)]

def boxR06RLRLLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486)]

def ruleR06RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RLRLLL : EfficientHigh.check ruleR06RLRLLL boxR06RLRLLL = true := by decide +kernel

theorem areaR06RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLLL boxR06RLRLLL).symm.trans geometryR06RLRLLL) hit

def boxR06RLRLLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486)]

def boxR06RLRLLRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486)]

def ruleR06RLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 9, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RLRLLRL : EfficientHigh.check ruleR06RLRLLRL boxR06RLRLLRL = true := by decide +kernel

theorem areaR06RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLLRL boxR06RLRLLRL).symm.trans geometryR06RLRLLRL) hit

def boxR06RLRLLRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486)]

def boxR06RLRLLRRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486)]

def ruleR06RLRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RLRLLRRL : EfficientHigh.check ruleR06RLRLLRRL boxR06RLRLLRRL = true := by decide +kernel

theorem areaR06RLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLLRRL boxR06RLRLLRRL).symm.trans geometryR06RLRLLRRL) hit

def boxR06RLRLLRRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486)]

def ruleR06RLRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLLRRR : EfficientHigh.check ruleR06RLRLLRRR boxR06RLRLLRRR = true := by decide +kernel

theorem areaR06RLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLLRRR boxR06RLRLLRRR).symm.trans geometryR06RLRLLRRR) hit

theorem areaR06RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLLRR 4 hit with left | right
  · exact areaR06RLRLLRRL p w left
  · exact areaR06RLRLLRRR p w right

theorem areaR06RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLLR 5 hit with left | right
  · exact areaR06RLRLLRL p w left
  · exact areaR06RLRLLRR p w right

theorem areaR06RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLL 7 hit with left | right
  · exact areaR06RLRLLL p w left
  · exact areaR06RLRLLR p w right

def boxR06RLRLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-11839963420357035,-10763603109415486)]

def boxR06RLRLRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def boxR06RLRLRLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def ruleR06RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 12, 9, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR06RLRLRLL : EfficientHigh.check ruleR06RLRLRLL boxR06RLRLRLL = true := by decide +kernel

theorem areaR06RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRLL boxR06RLRLRLL).symm.trans geometryR06RLRLRLL) hit

def boxR06RLRLRLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def boxR06RLRLRLRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def ruleR06RLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RLRLRLRL : EfficientHigh.check ruleR06RLRLRLRL boxR06RLRLRLRL = true := by decide +kernel

theorem areaR06RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRLRL boxR06RLRLRLRL).symm.trans geometryR06RLRLRLRL) hit

def boxR06RLRLRLRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def ruleR06RLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RLRLRLRR : EfficientHigh.check ruleR06RLRLRLRR boxR06RLRLRLRR = true := by decide +kernel

theorem areaR06RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRLRR boxR06RLRLRLRR).symm.trans geometryR06RLRLRLRR) hit

theorem areaR06RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLRLR 4 hit with left | right
  · exact areaR06RLRLRLRL p w left
  · exact areaR06RLRLRLRR p w right

theorem areaR06RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLRL 5 hit with left | right
  · exact areaR06RLRLRLL p w left
  · exact areaR06RLRLRLR p w right

def boxR06RLRLRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486)]

def ruleR06RLRLRR : FullHigh.Rule := .corner [⟨⟨36957648108322304,[12, 9, 1, 4, 10, 11, 0, 6]⟩,.terminal⟩,⟨⟨35099945929605632,[12, 9, 1, 3, 10, 11, 0, 6]⟩,.terminal⟩] .done

theorem geometryR06RLRLRR : EfficientHigh.check ruleR06RLRLRR boxR06RLRLRR = true := by decide +kernel

theorem areaR06RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRR boxR06RLRLRR).symm.trans geometryR06RLRLRR) hit

theorem areaR06RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLR 7 hit with left | right
  · exact areaR06RLRLRL p w left
  · exact areaR06RLRLRR p w right

theorem areaR06RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRL 7 hit with left | right
  · exact areaR06RLRLL p w left
  · exact areaR06RLRLR p w right

def boxR06RLRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-11839963420357035,-10763603109415486)]

def boxR06RLRRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-11839963420357035,-10763603109415486)]

def boxR06RLRRLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486)]

def ruleR06RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RLRRLL : EfficientHigh.check ruleR06RLRRLL boxR06RLRRLL = true := by decide +kernel

theorem areaR06RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRLL boxR06RLRRLL).symm.trans geometryR06RLRRLL) hit

def boxR06RLRRLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486)]

def ruleR06RLRRLR : FullHigh.Rule := .corner [⟨⟨37029639147060480,[9, 1, 4, 10, 11, 6, 12]⟩,.terminal⟩,⟨⟨35027954890867456,[9, 1, 3, 10, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR06RLRRLR : EfficientHigh.check ruleR06RLRRLR boxR06RLRRLR = true := by decide +kernel

theorem areaR06RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRLR boxR06RLRRLR).symm.trans geometryR06RLRRLR) hit

theorem areaR06RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRRL 7 hit with left | right
  · exact areaR06RLRRLL p w left
  · exact areaR06RLRRLR p w right

def boxR06RLRRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-11839963420357035,-10763603109415486)]

def boxR06RLRRRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def boxR06RLRRRLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def ruleR06RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 12, 9, 1, 3, 4, 10]⟩,(.cut 2 7 true (.side 12 true) (.cut 1 4 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RLRRRLL : EfficientHigh.check ruleR06RLRRRLL boxR06RLRRRLL = true := by decide +kernel

theorem areaR06RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRRLL boxR06RLRRRLL).symm.trans geometryR06RLRRRLL) hit

def boxR06RLRRRLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def boxR06RLRRRLRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def boxR06RLRRRLRLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-11301783264886261)]

def ruleR06RLRRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 12, 9, 1, 3, 4, 10]⟩,(.cut 2 7 true (.side 12 true) (.cut 1 4 true (.side 9 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))

theorem geometryR06RLRRRLRLL : EfficientHigh.check ruleR06RLRRRLRLL boxR06RLRRRLRLL = true := by decide +kernel

theorem areaR06RLRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRRLRLL boxR06RLRRRLRLL).symm.trans geometryR06RLRRRLRLL) hit

def boxR06RLRRRLRLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-11301783264886261,-10763603109415486)]

def ruleR06RLRRRLRLR : FullHigh.Rule := .corner [⟨⟨36910373220195328,[12, 9, 1, 4, 10, 11, 0, 6]⟩,.terminal⟩,⟨⟨35147220817732608,[12, 9, 1, 3, 10, 11, 0, 6]⟩,.terminal⟩] .done

theorem geometryR06RLRRRLRLR : EfficientHigh.check ruleR06RLRRRLRLR boxR06RLRRRLRLR = true := by decide +kernel

theorem areaR06RLRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRRLRLR boxR06RLRRRLRLR).symm.trans geometryR06RLRRRLRLR) hit

theorem areaR06RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRRRLRL 8 hit with left | right
  · exact areaR06RLRRRLRLL p w left
  · exact areaR06RLRRRLRLR p w right

def boxR06RLRRRLRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486)]

def ruleR06RLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RLRRRLRR : EfficientHigh.check ruleR06RLRRRLRR boxR06RLRRRLRR = true := by decide +kernel

theorem areaR06RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRRLRR boxR06RLRRRLRR).symm.trans geometryR06RLRRRLRR) hit

theorem areaR06RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRRRLR 4 hit with left | right
  · exact areaR06RLRRRLRL p w left
  · exact areaR06RLRRRLRR p w right

theorem areaR06RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRRRL 5 hit with left | right
  · exact areaR06RLRRRLL p w left
  · exact areaR06RLRRRLR p w right

def boxR06RLRRRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486)]

def ruleR06RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 9, 1, 3, 4, 10, 11]⟩,(.rotate 2 .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)

theorem geometryR06RLRRRR : EfficientHigh.check ruleR06RLRRRR boxR06RLRRRR = true := by decide +kernel

theorem areaR06RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRRR boxR06RLRRRR).symm.trans geometryR06RLRRRR) hit

theorem areaR06RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRRR 7 hit with left | right
  · exact areaR06RLRRRL p w left
  · exact areaR06RLRRRR p w right

theorem areaR06RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRR 7 hit with left | right
  · exact areaR06RLRRL p w left
  · exact areaR06RLRRR p w right

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLR 3 hit with left | right
  · exact areaR06RLRL p w left
  · exact areaR06RLRR p w right

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389)]

def boxR06RRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-9687242798473938)]

def boxR06RRLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-9687242798473938)]

def boxR06RRLLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-9687242798473938)]

def ruleR06RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RRLLL : EfficientHigh.check ruleR06RRLLL boxR06RRLLL = true := by decide +kernel

theorem areaR06RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLL boxR06RRLLL).symm.trans geometryR06RRLLL) hit

def boxR06RRLLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938)]

def boxR06RRLLRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938)]

def ruleR06RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RRLLRL : EfficientHigh.check ruleR06RRLLRL boxR06RRLLRL = true := by decide +kernel

theorem areaR06RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRL boxR06RRLLRL).symm.trans geometryR06RRLLRL) hit

def boxR06RRLLRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938)]

def ruleR06RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RRLLRR : EfficientHigh.check ruleR06RRLLRR boxR06RRLLRR = true := by decide +kernel

theorem areaR06RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRR boxR06RRLLRR).symm.trans geometryR06RRLLRR) hit

theorem areaR06RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLR 7 hit with left | right
  · exact areaR06RRLLRL p w left
  · exact areaR06RRLLRR p w right

theorem areaR06RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLL 7 hit with left | right
  · exact areaR06RRLLL p w left
  · exact areaR06RRLLR p w right

def boxR06RRLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-9687242798473938)]

def boxR06RRLRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-9687242798473938)]

def ruleR06RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RRLRL : EfficientHigh.check ruleR06RRLRL boxR06RRLRL = true := by decide +kernel

theorem areaR06RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRL boxR06RRLRL).symm.trans geometryR06RRLRL) hit

def boxR06RRLRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938)]

def ruleR06RRLRR : FullHigh.Rule := .corner [⟨⟨36637334663748608,[12, 9, 1, 4, 10, 11, 0, 6]⟩,.terminal⟩,⟨⟨35420259374179328,[12, 9, 1, 3, 10, 11, 0, 6]⟩,.terminal⟩] .done

theorem geometryR06RRLRR : EfficientHigh.check ruleR06RRLRR boxR06RRLRR = true := by decide +kernel

theorem areaR06RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRR boxR06RRLRR).symm.trans geometryR06RRLRR) hit

theorem areaR06RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLR 7 hit with left | right
  · exact areaR06RRLRL p w left
  · exact areaR06RRLRR p w right

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRL 3 hit with left | right
  · exact areaR06RRLL p w left
  · exact areaR06RRLR p w right

def boxR06RRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389)]

def boxR06RRRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389)]

def boxR06RRRLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389)]

def ruleR06RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RRRLL : EfficientHigh.check ruleR06RRRLL boxR06RRRLL = true := by decide +kernel

theorem areaR06RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLL boxR06RRRLL).symm.trans geometryR06RRRLL) hit

def boxR06RRRLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389)]

def ruleR06RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RRRLR : EfficientHigh.check ruleR06RRRLR boxR06RRRLR = true := by decide +kernel

theorem areaR06RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLR boxR06RRRLR).symm.trans geometryR06RRRLR) hit

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRL 7 hit with left | right
  · exact areaR06RRRLL p w left
  · exact areaR06RRRLR p w right

def boxR06RRRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389)]

def boxR06RRRRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389)]

def ruleR06RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RRRRL : EfficientHigh.check ruleR06RRRRL boxR06RRRRL = true := by decide +kernel

theorem areaR06RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRL boxR06RRRRL).symm.trans geometryR06RRRRL) hit

def boxR06RRRRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389)]

def ruleR06RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RRRRR : EfficientHigh.check ruleR06RRRRR boxR06RRRRR = true := by decide +kernel

theorem areaR06RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRR boxR06RRRRR).symm.trans geometryR06RRRRR) hit

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRR 7 hit with left | right
  · exact areaR06RRRRL p w left
  · exact areaR06RRRRR p w right

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 3 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (992,1457,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR07L : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(183930181552739446,191004419304767886),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR07RL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(191004419304767886,194541538180782106),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR07RRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(194541538180782106,196310097618789216),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR07RRRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR07RRRLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR07RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 12, 9, 1, 8, 10]⟩,.terminal⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR07RRRLL : EfficientHigh.check ruleR07RRRLL boxR07RRRLL = true := by decide +kernel

theorem areaR07RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRLL boxR07RRRLL).symm.trans geometryR07RRRLL) hit

def boxR07RRRLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR07RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 9, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR07RRRLR : EfficientHigh.check ruleR07RRRLR boxR07RRRLR = true := by decide +kernel

theorem areaR07RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRLR boxR07RRRLR).symm.trans geometryR07RRRLR) hit

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRL 8 hit with left | right
  · exact areaR07RRRLL p w left
  · exact areaR07RRRLR p w right

def boxR07RRRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR07RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR07RRRR : EfficientHigh.check ruleR07RRRR boxR07RRRR = true := by decide +kernel

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRR boxR07RRRR).symm.trans geometryR07RRRR) hit

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 7 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (992,1457,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR08L : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(183930181552739446,191004419304767886),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR08RL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(191004419304767886,194541538180782106),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR08RRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(194541538180782106,196310097618789216),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR08RRRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def boxR08RRRLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]

def ruleR08RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 9, 1, 3, 4, 10, 0]⟩,(.cut 1 6 true (.side 12 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RRRLL : EfficientHigh.check ruleR08RRRLL boxR08RRRLL = true := by decide +kernel

theorem areaR08RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLL boxR08RRRLL).symm.trans geometryR08RRRLL) hit

def boxR08RRRLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

def boxR08RRRLRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486)]

def ruleR08RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 9, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done)

theorem geometryR08RRRLRL : EfficientHigh.check ruleR08RRRLRL boxR08RRRLRL = true := by decide +kernel

theorem areaR08RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRL boxR08RRRLRL).symm.trans geometryR08RRRLRL) hit

def boxR08RRRLRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389)]

def boxR08RRRLRRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-9687242798473938)]

def boxR08RRRLRRLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-9687242798473938)]

def boxR08RRRLRRLLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-9687242798473938)]

def ruleR08RRRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR08RRRLRRLLL : EfficientHigh.check ruleR08RRRLRRLLL boxR08RRRLRRLLL = true := by decide +kernel

theorem areaR08RRRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRRLLL boxR08RRRLRRLLL).symm.trans geometryR08RRRLRRLLL) hit

def boxR08RRRLRRLLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938)]

def ruleR08RRRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 9, 1, 3, 4, 10, 11]⟩,(.cut 1 6 true (.side 12 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done)

theorem geometryR08RRRLRRLLR : EfficientHigh.check ruleR08RRRLRRLLR boxR08RRRLRRLLR = true := by decide +kernel

theorem areaR08RRRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRRLLR boxR08RRRLRRLLR).symm.trans geometryR08RRRLRRLLR) hit

theorem areaR08RRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLRRLL 7 hit with left | right
  · exact areaR08RRRLRRLLL p w left
  · exact areaR08RRRLRRLLR p w right

def boxR08RRRLRRLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-9687242798473938)]

def ruleR08RRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 12, 9, 1, 3, 4, 10]⟩,(.cut 2 7 true (.side 12 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) .done .done)))) .done)

theorem geometryR08RRRLRRLR : EfficientHigh.check ruleR08RRRLRRLR boxR08RRRLRRLR = true := by decide +kernel

theorem areaR08RRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRRLR boxR08RRRLRRLR).symm.trans geometryR08RRRLRRLR) hit

theorem areaR08RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLRRL 3 hit with left | right
  · exact areaR08RRRLRRLL p w left
  · exact areaR08RRRLRRLR p w right

def boxR08RRRLRRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389)]

def boxR08RRRLRRRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389)]

def boxR08RRRLRRRLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389)]

def ruleR08RRRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR08RRRLRRRLL : EfficientHigh.check ruleR08RRRLRRRLL boxR08RRRLRRRLL = true := by decide +kernel

theorem areaR08RRRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRRRLL boxR08RRRLRRRLL).symm.trans geometryR08RRRLRRRLL) hit

def boxR08RRRLRRRLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389)]

def ruleR08RRRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR08RRRLRRRLR : EfficientHigh.check ruleR08RRRLRRRLR boxR08RRRLRRRLR = true := by decide +kernel

theorem areaR08RRRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRRRLR boxR08RRRLRRRLR).symm.trans geometryR08RRRLRRRLR) hit

theorem areaR08RRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLRRRL 7 hit with left | right
  · exact areaR08RRRLRRRLL p w left
  · exact areaR08RRRLRRRLR p w right

def boxR08RRRLRRRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389)]

def ruleR08RRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) .done .done)))) .done)

theorem geometryR08RRRLRRRR : EfficientHigh.check ruleR08RRRLRRRR boxR08RRRLRRRR = true := by decide +kernel

theorem areaR08RRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRRRR boxR08RRRLRRRR).symm.trans geometryR08RRRLRRRR) hit

theorem areaR08RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLRRR 3 hit with left | right
  · exact areaR08RRRLRRRL p w left
  · exact areaR08RRRLRRRR p w right

theorem areaR08RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLRR 8 hit with left | right
  · exact areaR08RRRLRRL p w left
  · exact areaR08RRRLRRR p w right

theorem areaR08RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLR 8 hit with left | right
  · exact areaR08RRRLRL p w left
  · exact areaR08RRRLRR p w right

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRL 8 hit with left | right
  · exact areaR08RRRLL p w left
  · exact areaR08RRRLR p w right

def boxR08RRRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def ruleR08RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 9, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)

theorem geometryR08RRRR : EfficientHigh.check ruleR08RRRR boxR08RRRR = true := by decide +kernel

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRR boxR08RRRR).symm.trans geometryR08RRRR) hit

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 7 hit with left | right
  · exact areaR08RRRL p w left
  · exact areaR08RRRR p w right

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (992,1457,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(353711887601422013,355480447039429123),(205152894808824767,212227132560853208),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-12424818882365877,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-5091125543814383)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (992,1835,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10L : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-10763603109415486,-9687242798473938),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨60202342547014400,[2, 1, 8, 0]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10RL : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10RLL : Box := [(56593902016227524,75458536021636699),(374934600857507334,378471719733521554),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 8]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit

def boxR10RLR : Box := [(56593902016227524,75458536021636699),(378471719733521554,382008838609535774),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[2, 1, 8, 0]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[2, 1, 8, 0]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (992,1941,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(16815360144690,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11L : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(16815360144690,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨60202342547014400,[2, 1, 8, 0]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(16815360144690,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RL : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(16815360144690,10878787173485113),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RLL : Box := [(56593902016227524,75458536021636699),(374934600857507334,378471719733521554),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(16815360144690,10878787173485113),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RLLL : Box := [(56593902016227524,75458536021636699),(374934600857507334,378471719733521554),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(16815360144690,5447801266814901),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR11RLLL : EfficientHigh.check ruleR11RLLL boxR11RLLL = true := by decide +kernel

theorem areaR11RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLL boxR11RLLL).symm.trans geometryR11RLLL) hit

def boxR11RLLR : Box := [(56593902016227524,75458536021636699),(374934600857507334,378471719733521554),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(5447801266814901,10878787173485113),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 8]⟩,.terminal⟩] .done

theorem geometryR11RLLR : EfficientHigh.check ruleR11RLLR boxR11RLLR = true := by decide +kernel

theorem areaR11RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLR boxR11RLLR).symm.trans geometryR11RLLR) hit

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLL 5 hit with left | right
  · exact areaR11RLLL p w left
  · exact areaR11RLLR p w right

def boxR11RLR : Box := [(56593902016227524,75458536021636699),(378471719733521554,382008838609535774),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(16815360144690,10878787173485113),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[2, 1, 8, 0]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,75458536021636699),(374934600857507334,382008838609535774),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(16815360144690,10878787173485113),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[2, 1, 8, 0]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (992,1941,2,0) = some boxR11 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0992B000
