import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0016B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 2, 10, 1, 11, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR00RLL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]

theorem exactR00RLL : native3View.lookup (16,1113,8,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1113,8,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 11, 7, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨10196860503149824,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨61860733534778112,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (16,1113,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def boxR01LL : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 0, 2, 1, 11, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨10196860503149824,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨61860733534778112,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(1359848396685639,2719696793371278),(-4305441243766195,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 11, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (16,1113,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(28296951008113761,56593902016227522),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR02LLL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR02LLL : native3View.lookup (16,1208,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1208,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR02LLR : native3View.lookup (16,1208,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1208,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR02LRL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR02LRL : native3View.lookup (16,1208,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1208,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR02LRR : native3View.lookup (16,1208,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1208,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 7, 0]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 7, 0]⟩,.terminal⟩] .done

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

theorem source_R02 : hybridView.lookup (16,1208,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(28296951008113761,56593902016227522),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR03LLL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR03LLL : native3View.lookup (16,1208,4,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1208,4,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR03LLR : native3View.lookup (16,1208,5,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1208,5,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 6, 1, 11, 7, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) .done .done) .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(42445426512170641,56593902016227522),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 7, 0]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (16,1208,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨45471888933253120,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨25322042439783168,[11, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1263662664891648,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR04RRL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR04RRL : native3View.lookup (16,1309,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1309,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR04RRR : native3View.lookup (16,1309,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1309,1,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (16,1309,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (16,1309,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR06LL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨45471888933253120,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨25322042439783168,[11, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1263662664891648,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR06LRL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR06LRL : native3View.lookup (16,1309,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1309,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR06LRR : native3View.lookup (16,1309,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1309,3,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨45471888933253120,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨25322042439783168,[11, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1263662664891648,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR06RRL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 11]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR06RRR : native3View.lookup (16,1309,4,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1309,4,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (16,1309,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨31180272302101760,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨7753857274091008,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨20699214948689408,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨8590592968060160,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨3833656544985600,[11, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR07RRL : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨31180272302101760,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨7753857274091008,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨20699214948689408,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨8590592968060160,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨3833656544985600,[11, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,3) .done .done))

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 11, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (16,1356,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨31180272302101760,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨7753857274091008,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨20699214948689408,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨8590592968060160,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨3833656544985600,[11, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR08LRL : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨31180272302101760,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨7753857274091008,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨20699214948689408,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨8590592968060160,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨3833656544985600,[11, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,3) .done .done))

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR08RL : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨31180272302101760,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨7753857274091008,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨20699214948689408,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨8590592968060160,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨3833656544985600,[11, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (16,1356,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(21222713256085320,24759832132099540),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (16,1356,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(0,5439393586742556),(-17221764975064777,0)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,0)]

def boxR10LL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR10LLL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

theorem exactR10LLL : native3View.lookup (16,1407,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1407,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

theorem exactR10LLR : native3View.lookup (16,1407,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1407,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,0)]

def boxR10RL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR10RLL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

theorem exactR10RLL : native3View.lookup (16,1407,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1407,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

theorem exactR10RLR : native3View.lookup (16,1407,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1407,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 11, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (16,1407,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0),(0,5439393586742556),(-17221764975064777,0)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,0)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR11LLL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

theorem exactR11LLL : native3View.lookup (16,1407,4,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1407,4,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

theorem exactR11LLR : native3View.lookup (16,1407,5,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(16,1407,5,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,0)]

def boxR11RL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 7, 8, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) (.branch (1,1) .done .done) .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(35371188760142201,42445426512170641),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 11, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (16,1407,1,0) = some boxR11 := by native_decide
end FifthStrict.CloudMiddle.Native3P0016B005
