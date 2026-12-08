import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0563B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,4305441243766194)]
def boxR00L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,4305441243766194)]
def boxR00LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,4305441243766194)]
def boxR00LLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(0,4305441243766194)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done
def boxR00LLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(0,4305441243766194)]
def boxR00LR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,4305441243766194)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨45185062267866880,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3586549338708992,[0, 2, 1, 11, 12]⟩,.terminal⟩,⟨⟨23285982431352064,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(0,4305441243766194)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(0,4305441243766194)]
def boxR01L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(2719696793371278,5439393586742556),(0,4305441243766194)]
def boxR01LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(2719696793371278,5439393586742556),(0,4305441243766194)]
def boxR01LLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,4305441243766194)]
def boxR01LLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(2719696793371278,5439393586742556),(0,4305441243766194)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0),(2719696793371278,5439393586742556),(0,4305441243766194)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨45185062267866880,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3586549338708992,[0, 2, 1, 11, 12]⟩,.terminal⟩,⟨⟨23285982431352064,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(0,4305441243766194)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01LLR,boxR01LLR),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((563,266,0,0),boxR00),((563,266,2,0),boxR01)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((563,266,0,0),boxR00LLR),((563,266,1,0),boxR01LLL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 563 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 563 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 563 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 563 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem exactR00LLR : native3View.lookup (563,266,0,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(563,266,0,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (563,266,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem exactR01LLL : native3View.lookup (563,266,1,0) = some boxR01LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(563,266,1,0),boxR01LLL,exactR01LLL,hit⟩
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (563,266,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
end FifthStrict.CloudMiddle.Native3P0563B000
