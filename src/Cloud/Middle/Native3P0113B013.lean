import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-8610882487532389,0)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR00LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR00LLL : native3View.lookup (113,326,16,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,326,16,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00LLR : native3View.lookup (113,326,17,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,326,17,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR00RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (0,3) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR00RLR : native3View.lookup (113,326,18,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,326,18,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,326,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR01LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR01LLL : native3View.lookup (113,326,19,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,326,19,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01LLR : native3View.lookup (113,326,20,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,326,20,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR01RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR01RLR : native3View.lookup (113,326,21,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,326,21,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,326,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-8610882487532389,0)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR02LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR02LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 11, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR02LLR : native3View.lookup (113,326,22,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,326,22,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-4305441243766195,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 11, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,326,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-8610882487532389,0)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR03LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR03LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR03LLL : native3View.lookup (113,326,23,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,326,23,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR03LLR : native3View.lookup (113,326,24,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,326,24,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR03RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR03RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done .done) .done)

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR03RLR : native3View.lookup (113,326,25,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,326,25,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,326,7,0) = some boxR03 := by native_decide

def boxR04 : Box := [(62489100142917890,63668139768255964),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(62489100142917890,63668139768255964),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨24826359372183040,[0, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨13152493054441216,[0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨8320651617603328,[0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨10627787497860608,[4, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨4108858062662144,[0, 5, 10, 1, 4]⟩,.terminal⟩,⟨⟨11021444433177600,[4, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,0) .done .done)))) .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(62489100142917890,63668139768255964),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RL : Box := [(62489100142917890,63668139768255964),(83122293586334172,84006573305337727),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨24826359372183040,[0, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨13152493054441216,[0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨8320651617603328,[0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨10627787497860608,[4, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨4108858062662144,[0, 5, 10, 1, 4]⟩,.terminal⟩,⟨⟨11021444433177600,[4, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(62489100142917890,63668139768255964),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(62489100142917890,63668139768255964),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(62489100142917890,63668139768255964),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨24826359372183040,[0, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨13152493054441216,[0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨8320651617603328,[0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨10627787497860608,[4, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨4108858062662144,[0, 5, 10, 1, 4]⟩,.terminal⟩,⟨⟨11021444433177600,[4, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done))

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,332,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨28227209335470080,[1, 7, 12, 0, 9, 8, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15084744432715264,[10, 11, 7, 4, 12, 0, 9, 2, 5]⟩,(.cut 4 6 true (.side 0 true) .terminal (.cut 0 4 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10663578571627264,[7, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7124171263348480,[10, 11, 7, 12, 0, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5497784207962112,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5460106226804736,[0, 5, 1, 7, 4]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,1) .done (.branch (2,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (113,343,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,343,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨28227209335470080,[1, 7, 12, 0, 9, 8, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15084744432715264,[10, 11, 7, 4, 12, 0, 9, 2, 5]⟩,(.cut 4 6 true (.side 0 true) .terminal (.cut 0 4 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10663578571627264,[7, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7124171263348480,[10, 11, 7, 12, 0, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5497784207962112,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5460106226804736,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨28227209335470080,[1, 7, 12, 0, 9, 8, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15084744432715264,[10, 11, 7, 4, 12, 0, 9, 2, 5]⟩,(.cut 4 6 true (.side 0 true) .terminal (.cut 0 4 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10663578571627264,[7, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7124171263348480,[10, 11, 7, 12, 0, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5497784207962112,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5460106226804736,[0, 5, 1, 7, 4]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,1) .done (.branch (2,3) (.branch (0,3) .done .done) .done)))

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,343,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR06LL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 8, 5, 2, 1]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR06LRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR06LRL : native3View.lookup (113,345,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,345,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR06LRR : native3View.lookup (113,345,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,345,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 8, 5, 2, 1]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,345,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR07LL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 8, 5, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR07LRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR07LRL : native3View.lookup (113,345,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,345,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR07LRR : native3View.lookup (113,345,3,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,345,3,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 8, 5, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,345,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (113,351,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,351,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,351,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (113,351,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,351,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done .done) .done)

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (113,351,3,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,351,3,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (113,351,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,351,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,351,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨11416951759676416,[10, 11, 7, 4, 12, 0, 9, 2, 5]⟩,(.cut 4 6 true (.side 0 true) .terminal (.cut 0 4 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2306753590048768,[7, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18748270821071616,[1, 7, 12, 0, 9, 8, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10354229226180608,[5, 3, 1, 7, 4, 0]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1520215894006016,[1, 7, 12, 0, 9, 5, 3]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9903412084275712,[10, 11, 7, 12, 0, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17807760662668800,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10RLL : native3View.lookup (113,355,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,355,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨11416951759676416,[10, 11, 7, 4, 12, 0, 9, 2, 5]⟩,(.cut 4 6 true (.side 0 true) .terminal (.cut 0 4 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2306753590048768,[7, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18748270821071616,[1, 7, 12, 0, 9, 8, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10354229226180608,[5, 3, 1, 7, 4, 0]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1520215894006016,[1, 7, 12, 0, 9, 5, 3]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9903412084275712,[10, 11, 7, 12, 0, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17807760662668800,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨11416951759676416,[10, 11, 7, 4, 12, 0, 9, 2, 5]⟩,(.cut 4 6 true (.side 0 true) .terminal (.cut 0 4 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2306753590048768,[7, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18748270821071616,[1, 7, 12, 0, 9, 8, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10354229226180608,[5, 3, 1, 7, 4, 0]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1520215894006016,[1, 7, 12, 0, 9, 5, 3]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9903412084275712,[10, 11, 7, 12, 0, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17807760662668800,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,3) .done .done))

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,355,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (113,361,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,361,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨62871847170866688,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨9185746867061248,[0, 5, 3, 7, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,361,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (113,361,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,361,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨62871847170866688,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨9185746867061248,[0, 5, 3, 7, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,361,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (113,361,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,361,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (113,361,3,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,361,3,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨62871847170866688,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨9185746867061248,[0, 5, 3, 7, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,361,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR14L : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR14RL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR14RLL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR14RLL : native3View.lookup (113,368,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,368,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR14RLR : native3View.lookup (113,368,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,368,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR14RRL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR14RRL : native3View.lookup (113,368,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,368,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR14RRR : native3View.lookup (113,368,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,368,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,368,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,368,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B013
