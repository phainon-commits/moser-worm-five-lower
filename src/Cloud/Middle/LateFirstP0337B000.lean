import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0337B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,10878787173485113),(-8610882487532389,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-1359848396685640,-679924198342820),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR00RRL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR00RRRL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def boxR00RRRLL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-679924198342820,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-8610882487532389,0)]

def ruleR00RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00RRRLL : EfficientHigh.check ruleR00RRRLL boxR00RRRLL = true := by decide +kernel

theorem areaR00RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLL boxR00RRRLL).symm.trans geometryR00RRRLL) hit

def boxR00RRRLR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def boxR00RRRLRL : Box := [(56593902016227524,75458536021636699),(208690013684838987,210458573122846097),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def ruleR00RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00RRRLRL : EfficientHigh.check ruleR00RRRLRL boxR00RRRLRL = true := by decide +kernel

theorem areaR00RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRL boxR00RRRLRL).symm.trans geometryR00RRRLRL) hit

def boxR00RRRLRR : Box := [(56593902016227524,75458536021636699),(210458573122846097,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def boxR00RRRLRRL : Box := [(56593902016227524,75458536021636699),(210458573122846097,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def ruleR00RRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRLRRL : EfficientHigh.check ruleR00RRRLRRL boxR00RRRLRRL = true := by decide +kernel

theorem areaR00RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRRL boxR00RRRLRRL).symm.trans geometryR00RRRLRRL) hit

def boxR00RRRLRRR : Box := [(56593902016227524,75458536021636699),(210458573122846097,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def boxR00RRRLRRRL : Box := [(56593902016227524,75458536021636699),(210458573122846097,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00RRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRLRRRL : EfficientHigh.check ruleR00RRRLRRRL boxR00RRRLRRRL = true := by decide +kernel

theorem areaR00RRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRRRL boxR00RRRLRRRL).symm.trans geometryR00RRRLRRRL) hit

def boxR00RRRLRRRR : Box := [(56593902016227524,75458536021636699),(210458573122846097,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR00RRRLRRRR : EfficientHigh.check ruleR00RRRLRRRR boxR00RRRLRRRR = true := by decide +kernel

theorem areaR00RRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRRRR boxR00RRRLRRRR).symm.trans geometryR00RRRLRRRR) hit

theorem areaR00RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLRRR 8 hit with left | right
  · exact areaR00RRRLRRRL p w left
  · exact areaR00RRRLRRRR p w right

theorem areaR00RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLRR 4 hit with left | right
  · exact areaR00RRRLRRL p w left
  · exact areaR00RRRLRRR p w right

theorem areaR00RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLR 1 hit with left | right
  · exact areaR00RRRLRL p w left
  · exact areaR00RRRLRR p w right

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRL 6 hit with left | right
  · exact areaR00RRRLL p w left
  · exact areaR00RRRLR p w right

def boxR00RRRR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 7 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (337,30,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,0),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,0),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,10878787173485113),(-8610882487532389,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,0),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (337,30,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,10878787173485113),(-8610882487532389,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR02RL : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-1359848396685640,-679924198342820),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR02RRL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR02RRRL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def boxR02RRRLL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-679924198342820,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-8610882487532389,0)]

def ruleR02RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02RRRLL : EfficientHigh.check ruleR02RRRLL boxR02RRRLL = true := by decide +kernel

theorem areaR02RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLL boxR02RRRLL).symm.trans geometryR02RRRLL) hit

def boxR02RRRLR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def boxR02RRRLRL : Box := [(56593902016227524,75458536021636699),(208690013684838987,210458573122846097),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def ruleR02RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02RRRLRL : EfficientHigh.check ruleR02RRRLRL boxR02RRRLRL = true := by decide +kernel

theorem areaR02RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRL boxR02RRRLRL).symm.trans geometryR02RRRLRL) hit

def boxR02RRRLRR : Box := [(56593902016227524,75458536021636699),(210458573122846097,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def boxR02RRRLRRL : Box := [(56593902016227524,75458536021636699),(210458573122846097,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR02RRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 3, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLRRL : EfficientHigh.check ruleR02RRRLRRL boxR02RRRLRRL = true := by decide +kernel

theorem areaR02RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRRL boxR02RRRLRRL).symm.trans geometryR02RRRLRRL) hit

def boxR02RRRLRRR : Box := [(56593902016227524,75458536021636699),(210458573122846097,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02RRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1, 3, 4, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLR 1 hit with left | right
  · exact areaR02RRRLRL p w left
  · exact areaR02RRRLRR p w right

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRL 6 hit with left | right
  · exact areaR02RRRLL p w left
  · exact areaR02RRRLR p w right

def boxR02RRRR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR02RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 11, 3, 4, 6]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (337,30,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(0,2719696793371278),(-6196973263388134,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (337,35,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(0,2719696793371278),(-6197001365849808,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2573319357130602,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 3, 6]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (337,35,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(2719696793371278,5439393586742556),(-6164558154710172,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4168441743101584,0)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (337,35,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-6196973263388134,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-3957075923086071,-341765565642190)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (337,35,8,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-6164522846489093,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨55597039219256576,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨7689740933698048,[0, 2, 1, 11, 6]⟩,.terminal⟩,⟨⟨8770813884973312,[0, 9, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (337,35,9,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-2039772595028460,-1359848396685640),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-2039772595028460,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR08RL : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-2039772595028460,-1699810495857050),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR08RLL : Box := [(56593902016227524,66026219018932111),(206921454246831877,207805733965835432),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-2039772595028460,-1699810495857050),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit

def boxR08RLR : Box := [(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-2039772595028460,-1699810495857050),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR08RLRL : Box := [(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-2039772595028460,-1699810495857050),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RLRL : EfficientHigh.check ruleR08RLRL boxR08RLRL = true := by decide +kernel

theorem areaR08RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRL boxR08RLRL).symm.trans geometryR08RLRL) hit

def boxR08RLRR : Box := [(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-2039772595028460,-1699810495857050),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RLRRL : Box := [(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-2039772595028460,-1699810495857050),(-5919981710178518,-5650891632443131),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08RLRRL : EfficientHigh.check ruleR08RLRRL boxR08RLRRL = true := by decide +kernel

theorem areaR08RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRL boxR08RLRRL).symm.trans geometryR08RLRRL) hit

def boxR08RLRRR : Box := [(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-2039772595028460,-1699810495857050),(-5650891632443131,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RLRRRL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-2039772595028460,-1699810495857050),(-5650891632443131,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRRL : EfficientHigh.check ruleR08RLRRRL boxR08RLRRRL = true := by decide +kernel

theorem areaR08RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRL boxR08RLRRRL).symm.trans geometryR08RLRRRL) hit

def boxR08RLRRRR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-2039772595028460,-1699810495857050),(-5650891632443131,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRRR : EfficientHigh.check ruleR08RLRRRR boxR08RLRRRR = true := by decide +kernel

theorem areaR08RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRR boxR08RLRRRR).symm.trans geometryR08RLRRRR) hit

theorem areaR08RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRR 0 hit with left | right
  · exact areaR08RLRRRL p w left
  · exact areaR08RLRRRR p w right

theorem areaR08RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRR 6 hit with left | right
  · exact areaR08RLRRL p w left
  · exact areaR08RLRRR p w right

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLR 8 hit with left | right
  · exact areaR08RLRL p w left
  · exact areaR08RLRR p w right

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR08RRL : Box := [(56593902016227524,66026219018932111),(206921454246831877,207805733965835432),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR08RRLL : Box := [(56593902016227524,66026219018932111),(206921454246831877,207805733965835432),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RRLL : EfficientHigh.check ruleR08RRLL boxR08RRLL = true := by decide +kernel

theorem areaR08RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLL boxR08RRLL).symm.trans geometryR08RRLL) hit

def boxR08RRLR : Box := [(56593902016227524,66026219018932111),(206921454246831877,207805733965835432),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RRLRL : Box := [(56593902016227524,66026219018932111),(206921454246831877,207805733965835432),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-1699810495857050,-1359848396685640),(-5919981710178518,-5650891632443131),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08RRLRL : EfficientHigh.check ruleR08RRLRL boxR08RRLRL = true := by decide +kernel

theorem areaR08RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRL boxR08RRLRL).symm.trans geometryR08RRLRL) hit

def boxR08RRLRR : Box := [(56593902016227524,66026219018932111),(206921454246831877,207805733965835432),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-1699810495857050,-1359848396685640),(-5650891632443131,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RRLRRL : Box := [(56593902016227524,61310060517579817),(206921454246831877,207805733965835432),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-1699810495857050,-1359848396685640),(-5650891632443131,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLRRL : EfficientHigh.check ruleR08RRLRRL boxR08RRLRRL = true := by decide +kernel

theorem areaR08RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRRL boxR08RRLRRL).symm.trans geometryR08RRLRRL) hit

def boxR08RRLRRR : Box := [(61310060517579817,66026219018932111),(206921454246831877,207805733965835432),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-1699810495857050,-1359848396685640),(-5650891632443131,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLRRR : EfficientHigh.check ruleR08RRLRRR boxR08RRLRRR = true := by decide +kernel

theorem areaR08RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRRR boxR08RRLRRR).symm.trans geometryR08RRLRRR) hit

theorem areaR08RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLRR 0 hit with left | right
  · exact areaR08RRLRRL p w left
  · exact areaR08RRLRRR p w right

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLR 6 hit with left | right
  · exact areaR08RRLRL p w left
  · exact areaR08RRLRR p w right

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 8 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR08RRRL : Box := [(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RRRL : EfficientHigh.check ruleR08RRRL boxR08RRRL = true := by decide +kernel

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRL boxR08RRRL).symm.trans geometryR08RRRL) hit

def boxR08RRRR : Box := [(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done)) .done)

theorem geometryR08RRRR : EfficientHigh.check ruleR08RRRR boxR08RRRR = true := by decide +kernel

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRR boxR08RRRR).symm.trans geometryR08RRRR) hit

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 8 hit with left | right
  · exact areaR08RRRL p w left
  · exact areaR08RRRR p w right

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (337,35,12,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-4305441243766195,-1831910845739016),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-4305441243766195,-1831910845739016),(-2039772595028460,-1359848396685640),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-4305441243766195,-1831910845739016),(-2039772595028460,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 3, 6, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (337,35,15,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-6685253534987643,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨55596938048219904,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨7692423633743360,[0, 2, 1, 11, 6]⟩,.terminal⟩,⟨⟨8768232355964672,[0, 9, 2, 1, 6]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) (.branch (0,3) (.branch (1,0) .done .done) .done) .done))

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (337,38,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-6078681355287650,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨55586247845499904,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨7975890209560832,[0, 2, 1, 11, 6]⟩,.terminal⟩,⟨⟨8495455982867200,[0, 9, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (337,38,8,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR12L : Box := [(56593902016227524,75458536021636699),(212227132560853208,219301370312881648),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR12LL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR12LLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit

def boxR12LLR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR12LLRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR12LLRL : FullHigh.Rule := .corner [⟨⟨12947787494939136,[0, 7, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨48658517197092864,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨10451289345895936,[0, 2, 10, 11, 5, 6]⟩,.terminal⟩] .done

theorem geometryR12LLRL : EfficientHigh.check ruleR12LLRL boxR12LLRL = true := by decide +kernel

theorem areaR12LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRL boxR12LLRL).symm.trans geometryR12LLRL) hit

def boxR12LLRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR12LLRRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR12LLRRLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR12LLRRLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR12LLRRLL : EfficientHigh.check ruleR12LLRRLL boxR12LLRRLL = true := by decide +kernel

theorem areaR12LLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRRLL boxR12LLRRLL).symm.trans geometryR12LLRRLL) hit

def boxR12LLRRLR : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR12LLRRLRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR12LLRRLRL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR12LLRRLRL : EfficientHigh.check ruleR12LLRRLRL boxR12LLRRLRL = true := by decide +kernel

theorem areaR12LLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRRLRL boxR12LLRRLRL).symm.trans geometryR12LLRRLRL) hit

def boxR12LLRRLRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR12LLRRLRR : FullHigh.Rule := .corner [⟨⟨42247084631901952,[0, 7, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨7197832784195072,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨22612676621830912,[0, 8, 10, 11, 6]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR12LLRRLRR : EfficientHigh.check ruleR12LLRRLRR boxR12LLRRLRR = true := by decide +kernel

theorem areaR12LLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRRLRR boxR12LLRRLRR).symm.trans geometryR12LLRRLRR) hit

theorem areaR12LLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLRRLR 5 hit with left | right
  · exact areaR12LLRRLRL p w left
  · exact areaR12LLRRLRR p w right

theorem areaR12LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLRRL 5 hit with left | right
  · exact areaR12LLRRLL p w left
  · exact areaR12LLRRLR p w right

def boxR12LLRRR : Box := [(56593902016227524,75458536021636699),(213995691998860318,215764251436867428),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR12LLRRR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR12LLRRR : EfficientHigh.check ruleR12LLRRR boxR12LLRRR = true := by decide +kernel

theorem areaR12LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRRR boxR12LLRRR).symm.trans geometryR12LLRRR) hit

theorem areaR12LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLRR 1 hit with left | right
  · exact areaR12LLRRL p w left
  · exact areaR12LLRRR p w right

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLR 8 hit with left | right
  · exact areaR12LLRL p w left
  · exact areaR12LLRR p w right

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,75458536021636699),(215764251436867428,219301370312881648),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,75458536021636699),(219301370312881648,226375608064910089),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (337,161,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR13L : Box := [(56593902016227524,75458536021636699),(212227132560853208,219301370312881648),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR13LL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR13LLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit

def boxR13LLR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR13LLRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR13LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR13LLRL : EfficientHigh.check ruleR13LLRL boxR13LLRL = true := by decide +kernel

theorem areaR13LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLRL boxR13LLRL).symm.trans geometryR13LLRL) hit

def boxR13LLRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR13LLRRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR13LLRRLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR13LLRRLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13LLRRLL : EfficientHigh.check ruleR13LLRRLL boxR13LLRRLL = true := by decide +kernel

theorem areaR13LLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLRRLL boxR13LLRRLL).symm.trans geometryR13LLRRLL) hit

def boxR13LLRRLR : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR13LLRRLR : FullHigh.Rule := .corner [⟨⟨70597015873619200,[0, 7, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨1460578164308736,[8, 10, 11, 3, 4, 0, 7]⟩,.terminal⟩] (.branch (1,3) (.branch (0,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR13LLRRLR : EfficientHigh.check ruleR13LLRRLR boxR13LLRRLR = true := by decide +kernel

theorem areaR13LLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLRRLR boxR13LLRRLR).symm.trans geometryR13LLRRLR) hit

theorem areaR13LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLRRL 5 hit with left | right
  · exact areaR13LLRRLL p w left
  · exact areaR13LLRRLR p w right

def boxR13LLRRR : Box := [(56593902016227524,75458536021636699),(213995691998860318,215764251436867428),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR13LLRRR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13LLRRR : EfficientHigh.check ruleR13LLRRR boxR13LLRRR = true := by decide +kernel

theorem areaR13LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLRRR boxR13LLRRR).symm.trans geometryR13LLRRR) hit

theorem areaR13LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLRR 1 hit with left | right
  · exact areaR13LLRRL p w left
  · exact areaR13LLRRR p w right

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLR 8 hit with left | right
  · exact areaR13LLRL p w left
  · exact areaR13LLRR p w right

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,75458536021636699),(215764251436867428,219301370312881648),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,75458536021636699),(219301370312881648,226375608064910089),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (337,161,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR14L : Box := [(56593902016227524,75458536021636699),(212227132560853208,219301370312881648),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR14LL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR14LLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit

def boxR14LLR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR14LLRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR14LLRLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR14LLRLLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR14LLRLLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14LLRLLL : EfficientHigh.check ruleR14LLRLLL boxR14LLRLLL = true := by decide +kernel

theorem areaR14LLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRLLL boxR14LLRLLL).symm.trans geometryR14LLRLLL) hit

def boxR14LLRLLR : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR14LLRLLRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR14LLRLLRL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14LLRLLRL : EfficientHigh.check ruleR14LLRLLRL boxR14LLRLLRL = true := by decide +kernel

theorem areaR14LLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRLLRL boxR14LLRLLRL).symm.trans geometryR14LLRLLRL) hit

def boxR14LLRLLRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR14LLRLLRRL : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR14LLRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LLRLLRRL : EfficientHigh.check ruleR14LLRLLRRL boxR14LLRLLRRL = true := by decide +kernel

theorem areaR14LLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRLLRRL boxR14LLRLLRRL).symm.trans geometryR14LLRLLRRL) hit

def boxR14LLRLLRRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR14LLRLLRRR : FullHigh.Rule := .corner [⟨⟨2284444381342720,[4, 0, 9, 8, 10, 1, 3]⟩,.terminal⟩,⟨⟨69773149656585216,[0, 7, 8, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR14LLRLLRRR : EfficientHigh.check ruleR14LLRLLRRR boxR14LLRLLRRR = true := by decide +kernel

theorem areaR14LLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRLLRRR boxR14LLRLLRRR).symm.trans geometryR14LLRLLRRR) hit

theorem areaR14LLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLRLLRR 0 hit with left | right
  · exact areaR14LLRLLRRL p w left
  · exact areaR14LLRLLRRR p w right

theorem areaR14LLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLRLLR 5 hit with left | right
  · exact areaR14LLRLLRL p w left
  · exact areaR14LLRLLRR p w right

theorem areaR14LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLRLL 5 hit with left | right
  · exact areaR14LLRLLL p w left
  · exact areaR14LLRLLR p w right

def boxR14LLRLR : Box := [(56593902016227524,75458536021636699),(213995691998860318,215764251436867428),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR14LLRLR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14LLRLR : EfficientHigh.check ruleR14LLRLR boxR14LLRLR = true := by decide +kernel

theorem areaR14LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRLR boxR14LLRLR).symm.trans geometryR14LLRLR) hit

theorem areaR14LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLRL 1 hit with left | right
  · exact areaR14LLRLL p w left
  · exact areaR14LLRLR p w right

def boxR14LLRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR14LLRR : FullHigh.Rule := .corner [⟨⟨70650681334419968,[0, 7, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨1406912703507968,[0, 7, 8, 1, 3, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (1,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR14LLRR : EfficientHigh.check ruleR14LLRR boxR14LLRR = true := by decide +kernel

theorem areaR14LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRR boxR14LLRR).symm.trans geometryR14LLRR) hit

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLR 8 hit with left | right
  · exact areaR14LLRL p w left
  · exact areaR14LLRR p w right

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(56593902016227524,75458536021636699),(215764251436867428,219301370312881648),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,75458536021636699),(219301370312881648,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (337,161,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR15L : Box := [(56593902016227524,75458536021636699),(212227132560853208,219301370312881648),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR15LL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR15LLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit

def boxR15LLR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR15LLRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR15LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done))) .done)

theorem geometryR15LLRL : EfficientHigh.check ruleR15LLRL boxR15LLRL = true := by decide +kernel

theorem areaR15LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRL boxR15LLRL).symm.trans geometryR15LLRL) hit

def boxR15LLRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR15LLRRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR15LLRRLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR15LLRRLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15LLRRLL : EfficientHigh.check ruleR15LLRRLL boxR15LLRRLL = true := by decide +kernel

theorem areaR15LLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRRLL boxR15LLRRLL).symm.trans geometryR15LLRRLL) hit

def boxR15LLRRLR : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR15LLRRLRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR15LLRRLRL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15LLRRLRL : EfficientHigh.check ruleR15LLRRLRL boxR15LLRRLRL = true := by decide +kernel

theorem areaR15LLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRRLRL boxR15LLRRLRL).symm.trans geometryR15LLRRLRL) hit

def boxR15LLRRLRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-679924198342820,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR15LLRRLRRL : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-679924198342820,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR15LLRRLRRL : FullHigh.Rule := .corner [⟨⟨70597015873619200,[0, 7, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨478060875290624,[0, 7, 8, 10, 3, 4]⟩,.terminal⟩,⟨⟨982517289018112,[0, 7, 8, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15LLRRLRRL : EfficientHigh.check ruleR15LLRRLRRL boxR15LLRRLRRL = true := by decide +kernel

theorem areaR15LLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRRLRRL boxR15LLRRLRRL).symm.trans geometryR15LLRRLRRL) hit

def boxR15LLRRLRRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-679924198342820,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR15LLRRLRRR : FullHigh.Rule := .corner [⟨⟨704467437110528,[8, 10, 11, 3, 4, 0, 7]⟩,.terminal⟩,⟨⟨70597015873619456,[0, 7, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨756110727197952,[0, 7, 8, 10, 11, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (0,1) .done .done) .done)

theorem geometryR15LLRRLRRR : EfficientHigh.check ruleR15LLRRLRRR boxR15LLRRLRRR = true := by decide +kernel

theorem areaR15LLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRRLRRR boxR15LLRRLRRR).symm.trans geometryR15LLRRLRRR) hit

theorem areaR15LLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRRLRR 0 hit with left | right
  · exact areaR15LLRRLRRL p w left
  · exact areaR15LLRRLRRR p w right

theorem areaR15LLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRRLR 5 hit with left | right
  · exact areaR15LLRRLRL p w left
  · exact areaR15LLRRLRR p w right

theorem areaR15LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRRL 5 hit with left | right
  · exact areaR15LLRRLL p w left
  · exact areaR15LLRRLR p w right

def boxR15LLRRR : Box := [(56593902016227524,75458536021636699),(213995691998860318,215764251436867428),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR15LLRRR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15LLRRR : EfficientHigh.check ruleR15LLRRR boxR15LLRRR = true := by decide +kernel

theorem areaR15LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRRR boxR15LLRRR).symm.trans geometryR15LLRRR) hit

theorem areaR15LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRR 1 hit with left | right
  · exact areaR15LLRRL p w left
  · exact areaR15LLRRR p w right

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLR 8 hit with left | right
  · exact areaR15LLRL p w left
  · exact areaR15LLRR p w right

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,75458536021636699),(215764251436867428,219301370312881648),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,75458536021636699),(219301370312881648,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (337,161,7,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0337B000
