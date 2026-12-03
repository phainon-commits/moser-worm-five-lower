import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0010B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-21757574346970227),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR00RRL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

theorem exactR00RRL : native3View.lookup (10,143,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,143,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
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

theorem source_R00 : hybridView.lookup (10,143,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-21757574346970227),(-17221764975064777,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-17221764975064777,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,17221764975064777)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-8610882487532389,0),(-10878787173485114,0),(0,17221764975064777)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-17221764975064777,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,17221764975064777)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR01RRL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR01RRL : native3View.lookup (10,143,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,143,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 11, 12]⟩,.terminal⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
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

theorem source_R01 : hybridView.lookup (10,143,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-21757574346970227),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR02LL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR02LRL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

theorem exactR02LRL : native3View.lookup (10,143,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,143,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR02RL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR02RRL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

theorem exactR02RRL : native3View.lookup (10,143,3,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,143,3,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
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

theorem source_R02 : hybridView.lookup (10,143,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-21757574346970227),(-17221764975064777,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-17221764975064777,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR03LL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,17221764975064777)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-8610882487532389,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR03LRL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR03LRL : native3View.lookup (10,143,4,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,143,4,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-43515148693940453,-32636361520455340),(-8610882487532389,0),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-17221764975064777,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR03RL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,17221764975064777)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 1]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR03RRL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR03RRL : native3View.lookup (10,143,5,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,143,5,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 1, 11, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (10,143,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(0,17221764975064777)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR04LL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 1, 11, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR04LRL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

theorem exactR04LRL : native3View.lookup (10,143,6,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,143,6,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR04RL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,17221764975064777)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 6, 1]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR04RRL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR04RRL : native3View.lookup (10,143,7,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,143,7,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (10,143,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(0,17221764975064777)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 6, 1, 11, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR05LRL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

theorem exactR05LRL : native3View.lookup (10,143,8,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,143,8,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR05RL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,17221764975064777)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 6, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR05RRL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR05RRL : native3View.lookup (10,143,9,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,143,9,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 11]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (10,143,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(0,17221764975064777)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR06LL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR06LRL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR06RL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,17221764975064777)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR06RRL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (10,143,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(0,17221764975064777)]

def boxR07L : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR07LL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR07LRL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 12, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR07RL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,17221764975064777)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 6, 1]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,17221764975064777)]

def boxR07RRL : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(56593902016227524,75458536021636699),(28296951008113761,56593902016227522),(0,14148475504056880),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 11, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (10,143,7,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08LL : Box := [(56593902016227524,58951981266903670),(0,7074237752028440),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 1, 8]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,0) .done .done))

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (10,167,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 1, 11]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (10,167,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 6, 1]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 1]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 6, 1, 11]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (10,167,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR11L : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LLL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-27196967933712784,-24477271140341506),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (10,167,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12LLL : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨27993032101132544,[4, 9, 2, 1, 3]⟩,.terminal⟩,⟨⟨27351007557870336,[4, 9, 2, 1]⟩,.terminal⟩,⟨⟨3590009567726080,[9, 2, 6, 1, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1379758771020800,[4, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨10690998459369216,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1052787580808960,[4, 5, 2, 1, 11]⟩,.terminal⟩] (.branch (2,0) .done (.branch (2,3) .done .done))

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 1, 11, 3]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12LRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨27993032101132544,[4, 9, 2, 1, 3]⟩,.terminal⟩,⟨⟨27351007557870336,[4, 9, 2, 1]⟩,.terminal⟩,⟨⟨3590009567726080,[9, 2, 6, 1, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1379758771020800,[4, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨10690998459369216,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1052787580808960,[4, 5, 2, 1, 11]⟩,.terminal⟩] (.branch (2,0) .done (.branch (2,3) .done .done))

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨27993032101132544,[4, 9, 2, 1, 3]⟩,.terminal⟩,⟨⟨27351007557870336,[4, 9, 2, 1]⟩,.terminal⟩,⟨⟨3590009567726080,[9, 2, 6, 1, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1379758771020800,[4, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨10690998459369216,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1052787580808960,[4, 5, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (10,193,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR13L : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LL : Box := [(56593902016227524,58951981266903670),(0,7074237752028440),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LLL : Box := [(56593902016227524,58951981266903670),(0,7074237752028440),(0,7074237752028440),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13LLL : native3View.lookup (10,198,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,198,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(56593902016227524,58951981266903670),(0,7074237752028440),(0,7074237752028440),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 1, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LRL : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (10,198,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,198,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13LRR : native3View.lookup (10,198,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,198,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (10,198,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR14L : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 5, 6, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (2,3) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,58951981266903670),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 5, 6, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (10,198,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15LL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 6, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (10,198,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0010B000
