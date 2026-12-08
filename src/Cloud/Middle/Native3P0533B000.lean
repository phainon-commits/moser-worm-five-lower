import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0533B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,10878787173485113),(-8610882487532389,0)]
def boxR00L : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,10878787173485113),(-8610882487532389,0)]
def boxR00LL : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]
def boxR00LLL : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 3, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done
def boxR00LLR : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]
def boxR00LR : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 10, 11, 5]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done)) .done)
def boxR00R : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,10878787173485113),(-8610882487532389,0)]
def boxR00RL : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]
def boxR00RLL : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 3, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done
def boxR00RLR : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]
def boxR00RR : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]
def boxR00RRL : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-27196967933712784,-21757574346970227),(0,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]
def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 3, 10, 11, 1, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR00RRR : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]
def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 10, 11, 4, 5]⟩,.terminal⟩] .done
def boxR01 : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,10878787173485113),(-8610882487532389,0)]
def boxR01L : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,10878787173485113),(-8610882487532389,0)]
def boxR01LL : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]
def boxR01LLL : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 3, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR01LLR : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]
def boxR01LR : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]
def boxR01LRL : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-27196967933712784,-21757574346970227),(0,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 3, 10, 11, 5]⟩,(.rotate 5 .terminal)⟩] .done
def boxR01LRR : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]
def boxR01R : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,10878787173485113),(-8610882487532389,0)]
def boxR01RL : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]
def boxR01RLL : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 3, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR01RLR : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]
def boxR01RR : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]
def boxR01RRL : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-27196967933712784,-21757574346970227),(0,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]
def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 3, 10, 11, 5]⟩,(.rotate 5 .terminal)⟩] .done
def boxR01RRR : Box := [(0,18864634005409174),(304192223337222931,311266461089251372),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-27196967933712784,-21757574346970227),(0,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LR,boxR00LR),(ruleR00RLL,boxR00RLL),(ruleR00RRL,boxR00RRL),(ruleR00RRR,boxR00RRR),(ruleR01LLL,boxR01LLL),(ruleR01LRL,boxR01LRL),(ruleR01RLL,boxR01RLL),(ruleR01RRL,boxR01RRL)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((533,24,0,0),boxR00),((533,24,1,0),boxR01)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((533,24,0,0),boxR00LLR),((533,24,1,0),boxR00RLR),((533,24,2,0),boxR01LLR),((533,24,3,0),boxR01LRR),((533,24,4,0),boxR01RLR),((533,24,5,0),boxR01RRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 533 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 533 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 533 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 533 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem exactR00LLR : native3View.lookup (533,24,0,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(533,24,0,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)
theorem exactR00RLR : native3View.lookup (533,24,1,0) = some boxR00RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(533,24,1,0),boxR00RLR,exactR00RLR,hit⟩
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 4 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)
theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (533,24,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)
theorem exactR01LLR : native3View.lookup (533,24,2,0) = some boxR01LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(533,24,2,0),boxR01LLR,exactR01LLR,hit⟩
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)
theorem exactR01LRR : native3View.lookup (533,24,3,0) = some boxR01LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(533,24,3,0),boxR01LRR,exactR01LRR,hit⟩
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 4 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)
theorem exactR01RLR : native3View.lookup (533,24,4,0) = some boxR01RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(533,24,4,0),boxR01RLR,exactR01RLR,hit⟩
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 4 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)
theorem exactR01RRR : native3View.lookup (533,24,5,0) = some boxR01RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(533,24,5,0),boxR01RRR,exactR01RRR,hit⟩
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (533,24,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
end FifthStrict.CloudMiddle.Native3P0533B000
