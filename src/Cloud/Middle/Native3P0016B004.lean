import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0016B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR00LL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR00LLL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR00LLL : native3View.lookup (16,1069,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1069,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 6, 1, 11, 8, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR00RLL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR00RLL : native3View.lookup (16,1069,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1069,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR00RRL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR00RRL : native3View.lookup (16,1069,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1069,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR00RRR : native3View.lookup (16,1069,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1069,3,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (16,1069,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 8, 0]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 7, 8, 0]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (16,1069,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR02LLL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR02LLL : native3View.lookup (16,1069,4,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1069,4,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 11, 8, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 8, 0]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR02RLL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR02RLL : native3View.lookup (16,1069,5,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1069,5,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR02RLR : native3View.lookup (16,1069,6,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1069,6,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR02RRL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR02RRL : native3View.lookup (16,1069,7,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1069,7,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR02RRR : native3View.lookup (16,1069,8,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1069,8,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (16,1069,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,0)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 10, 1, 11, 7, 8, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR03LRL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 10, 1, 11, 7, 8, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-8610882487532389,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 10, 1, 11, 7, 8, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (16,1070,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,0)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 10, 1, 11, 7, 8, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR04LRL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 10, 1, 11, 7, 8, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

theorem exactR04LRR : native3View.lookup (16,1070,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1070,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-8610882487532389,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 10, 1, 11, 7, 8, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (16,1070,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR05LLL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨34277891162051328,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31574364455606272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6205338420270336,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR05LRL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨34277891162051328,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31574364455606272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6205338420270336,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 4 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR05RLL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨34277891162051328,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31574364455606272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6205338420270336,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 4 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR05RRL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨34277891162051328,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31574364455606272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6205338420270336,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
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

theorem source_R05 : hybridView.lookup (16,1072,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR06LLL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨34277891162051328,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31574364455606272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6205338420270336,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 11, 3, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR06LRL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨34277891162051328,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31574364455606272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6205338420270336,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

theorem exactR06LRR : native3View.lookup (16,1072,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1072,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR06RLL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨34277891162051328,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31574364455606272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6205338420270336,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 11, 3, 7, 4, 8]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 4 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR06RRL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨34277891162051328,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31574364455606272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6205338420270336,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 11, 4]⟩,(.cut 4 6 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (0,3) .done (.branch (0,0) (.branch (2,3) (.branch (2,0) (.branch (2,1) .done .done) .done) .done) .done)) .done)))

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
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

theorem source_R06 : hybridView.lookup (16,1072,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR07LLL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨34277891162051328,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31574364455606272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6205338420270336,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 4 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR07LRL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨34277891162051328,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31574364455606272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6205338420270336,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 4 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR07RLL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨34277891162051328,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31574364455606272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6205338420270336,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR07RRL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨34277891162051328,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31574364455606272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6205338420270336,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (16,1072,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 6 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR08RLL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨34277891162051328,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31574364455606272,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6205338420270336,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 10, 1, 11, 7, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 7, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done)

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

theorem source_R08 : hybridView.lookup (16,1072,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,0)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR09LRL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-8610882487532389,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (16,1073,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,0)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR10LRL : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-17221764975064777,-8610882487532389)]

theorem exactR10LRR : native3View.lookup (16,1073,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1073,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(0,28296951008113761),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-8610882487532389,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (16,1073,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(28296951008113761,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR11LLL : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR11LLL : native3View.lookup (16,1076,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1076,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR11LLR : native3View.lookup (16,1076,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1076,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR11LRL : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR11LRL : native3View.lookup (16,1076,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1076,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR11LRR : native3View.lookup (16,1076,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1076,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR11RL : Box := [(66026219018932111,70742377520284405),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR11RLL : Box := [(66026219018932111,70742377520284405),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR11RLL : native3View.lookup (16,1076,4,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1076,4,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,70742377520284405),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR11RLR : native3View.lookup (16,1076,5,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1076,5,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,70742377520284405),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (16,1076,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 0]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR12LRL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR12LRL : native3View.lookup (16,1113,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1113,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR12LRR : native3View.lookup (16,1113,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1113,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 0]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR12RRL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR12RRL : native3View.lookup (16,1113,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1113,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR12RRR : native3View.lookup (16,1113,3,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1113,3,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (16,1113,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 0]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (16,1113,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR14LLL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR14LLL : native3View.lookup (16,1113,4,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1113,4,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR14LLR : native3View.lookup (16,1113,5,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1113,5,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨10196860503149824,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨61860733534778112,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR14RLL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR14RLL : native3View.lookup (16,1113,6,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1113,6,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR14RLR : native3View.lookup (16,1113,7,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1113,7,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨10196860503149824,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨61860733534778112,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (16,1113,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR15LLL : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 1, 11]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 1, 11, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨10196860503149824,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨61860733534778112,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 1, 11]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 11, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨10196860503149824,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨61860733534778112,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))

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

theorem source_R15 : hybridView.lookup (16,1113,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0016B004
