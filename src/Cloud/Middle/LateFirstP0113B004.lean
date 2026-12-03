import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0113B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR00LLL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 1, 7, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit

def boxR00LLR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR00LLRL : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR00LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00LLRL : EfficientHigh.check ruleR00LLRL boxR00LLRL = true := by decide +kernel

theorem areaR00LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRL boxR00LLRL).symm.trans geometryR00LLRL) hit

def boxR00LLRR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR00LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 11, 7]⟩,.terminal⟩] .done

theorem geometryR00LLRR : EfficientHigh.check ruleR00LLRR boxR00LLRR = true := by decide +kernel

theorem areaR00LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRR boxR00LLRR).symm.trans geometryR00LLRR) hit

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLR 2 hit with left | right
  · exact areaR00LLRL p w left
  · exact areaR00LLRR p w right

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 0 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR00LRL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 1, 7, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit

def boxR00LRR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR00LRRL : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR00LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00LRRL : EfficientHigh.check ruleR00LRRL boxR00LRRL = true := by decide +kernel

theorem areaR00LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRL boxR00LRRL).symm.trans geometryR00LRRL) hit

def boxR00LRRR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR00LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 11, 7]⟩,.terminal⟩] .done

theorem geometryR00LRRR : EfficientHigh.check ruleR00LRRR boxR00LRRR = true := by decide +kernel

theorem areaR00LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRR boxR00LRRR).symm.trans geometryR00LRRR) hit

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRR 2 hit with left | right
  · exact areaR00LRRL p w left
  · exact areaR00LRRR p w right

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 0 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-9687242798473938,-9149062643003164),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR00RLL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-9687242798473938,-9149062643003164),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 1, 7, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-9687242798473938,-9149062643003164),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR00RLRL : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-9687242798473938,-9149062643003164),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := by decide +kernel

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit

def boxR00RLRR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-9687242798473938,-9149062643003164),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR00RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 11, 7]⟩,.terminal⟩] .done

theorem geometryR00RLRR : EfficientHigh.check ruleR00RLRR boxR00RLRR = true := by decide +kernel

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRR boxR00RLRR).symm.trans geometryR00RLRR) hit

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 2 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 0 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 11, 1, 3, 7, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (1,0) .done .done))

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (113,1244,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RRL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 0 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (113,1255,7,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10708806123899408,10878787173485113),(-6383755914621668,-4305441243766195),(0,679924198342819),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10708806123899408,10878787173485113),(-6383755914621668,-4305441243766195),(0,679924198342819),(-8072702332061615,-7803612254326228),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10708806123899408,10878787173485113),(-6383755914621668,-4305441243766195),(0,679924198342819),(-7803612254326228,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,1768559438007110),(10708806123899408,10878787173485113),(-6383755914621668,-4305441243766195),(0,679924198342819),(-7803612254326228,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(1768559438007110,3537118876014220),(10708806123899408,10878787173485113),(-6383755914621668,-4305441243766195),(0,679924198342819),(-7803612254326228,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(1768559438007110,3537118876014220),(10708806123899408,10878787173485113),(-6383755914621668,-4305441243766195),(0,339962099171409),(-7803612254326228,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02RRLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(1768559438007110,3537118876014220),(10708806123899408,10878787173485113),(-6383755914621668,-5344598579193932),(0,339962099171409),(-7803612254326228,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRLL : EfficientHigh.check ruleR02RRLL boxR02RRLL = true := by decide +kernel

theorem areaR02RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLL boxR02RRLL).symm.trans geometryR02RRLL) hit

def boxR02RRLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(1768559438007110,3537118876014220),(10708806123899408,10878787173485113),(-5344598579193932,-4305441243766195),(0,339962099171409),(-7803612254326228,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02RRLR : FullHigh.Rule := .corner [⟨⟨43254686749249024,[12, 0, 8, 5, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨1894655094254592,[5, 1, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨22767578607130368,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩,⟨⟨4140673587293952,[0, 5, 10, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02RRLR : EfficientHigh.check ruleR02RRLR boxR02RRLR = true := by decide +kernel

theorem areaR02RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLR boxR02RRLR).symm.trans geometryR02RRLR) hit

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRL 4 hit with left | right
  · exact areaR02RRLL p w left
  · exact areaR02RRLR p w right

def boxR02RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(1768559438007110,3537118876014220),(10708806123899408,10878787173485113),(-6383755914621668,-4305441243766195),(339962099171409,679924198342819),(-7803612254326228,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (113,1262,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6334076526988159,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 3, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (113,1295,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(9518938776799473,10878787173485113),(-5720252471024189,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 3, 7, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (113,1297,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6197141157582242,-4305441243766195),(0,679924198342819),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (113,1298,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8228144973920233,-4305441243766195),(0,679924198342819),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(63668139768255964,64847179393594037),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8228144973920233,-4305441243766195),(0,679924198342819),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(64847179393594037,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8228144973920233,-4305441243766195),(0,679924198342819),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨39244037835067648,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨6484804779290112,[5, 1, 3, 7, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3241786702525440,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨12911006817240832,[2, 1, 3, 7, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10175957903803904,[0, 2, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (113,1298,7,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7428004479356154,-4305441243766195),(0,679924198342819),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (113,1298,9,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨18817241647642368,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨23036154052806144,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨27871763342357760,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨2332434995121664,[0, 2, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (113,1300,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,64847179393594037),(83122293586334172,84890853024341283),(0,7074237752028440),(9026444396956641,10878787173485113),(-5481841274238420,-4325667089836700),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (113,1305,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,64847179393594037),(83122293586334172,84890853024341283),(0,7074237752028440),(9026444396956641,10878787173485113),(-5481841274238420,-4325667089836700),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (113,1305,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-7707582179615791,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-7707582179615791,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-7707582179615791,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (113,1437,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-5112711476972357),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-5112711476972357,-4843621399236970),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-5112711476972357,-4843621399236970),(0,1359848396685639),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-5112711476972357,-4843621399236970),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (113,1437,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-8072702332061615,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨63061704230140416,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨4758447513843456,[0, 2, 3, 7, 12]⟩,.terminal⟩,⟨⟨4237442293944064,[0, 2, 3, 11, 7]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (113,1460,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-5919981710178518,-5785436671310825),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(60131020892241743,60720540704910780),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-5919981710178518,-5785436671310825),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(60720540704910780,61310060517579817),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-5919981710178518,-5785436671310825),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR14RL : Box := [(60720540704910780,61310060517579817),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16488161809813373),(-5919981710178518,-5785436671310825),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR14RLL : Box := [(60720540704910780,61015300611245298),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16488161809813373),(-5919981710178518,-5785436671310825),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR14RLLL : Box := [(60720540704910780,61015300611245298),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16488161809813373),(-5919981710178518,-5785436671310825),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

def ruleR14RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 11, 7, 4, 12]⟩,(.cut 4 10 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR14RLLL : EfficientHigh.check ruleR14RLLL boxR14RLLL = true := by decide +kernel

theorem areaR14RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLLL boxR14RLLL).symm.trans geometryR14RLLL) hit

def boxR14RLLR : Box := [(60720540704910780,61015300611245298),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16488161809813373),(-5919981710178518,-5785436671310825),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR14RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR14RLLR : EfficientHigh.check ruleR14RLLR boxR14RLLR = true := by decide +kernel

theorem areaR14RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLLR boxR14RLLR).symm.trans geometryR14RLLR) hit

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLL 7 hit with left | right
  · exact areaR14RLLL p w left
  · exact areaR14RLLR p w right

def boxR14RLR : Box := [(61015300611245298,61310060517579817),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16488161809813373),(-5919981710178518,-5785436671310825),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 0 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(60720540704910780,61310060517579817),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16488161809813373,16658142859399078),(-5919981710178518,-5785436671310825),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (113,1483,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-11687705724154893,-8610882487532389),(10878787173485113,13598483966856391),(-16014426296016427,-15069044353181680),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 7, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (113,1625,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0113B004
