import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0025B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-1076360310941549,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR00LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 5, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00LLR : native3View.lookup (25,93,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(25,93,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR00LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 10, 11, 1, 3, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR00LRR : native3View.lookup (25,93,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(25,93,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR00RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00RLR : native3View.lookup (25,93,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(25,93,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (25,93,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-1076360310941549,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR01LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 5, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01LLR : native3View.lookup (25,93,3,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(25,93,3,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR01LRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 5, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR01LRR : native3View.lookup (25,93,4,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(25,93,4,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR01RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01RLR : native3View.lookup (25,93,5,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(25,93,5,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR01RRL : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR01RRR : native3View.lookup (25,93,6,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(25,93,6,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (25,93,1,0) = some boxR01 := by native_decide
end FifthStrict.CloudMiddle.Native3P0025B000
