import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0798B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(0,8610882487532388)]
def boxR00L : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,8610882487532388)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,8610882487532388)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,8610882487532388)]
def boxR01L : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,8610882487532388)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,8610882487532388)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(0,8610882487532388)]
def boxR02L : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,8610882487532388)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done)
def boxR03 : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(0,8610882487532388)]
def boxR03L : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,8610882487532388)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,8610882487532388)]
def boxR03RL : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def boxR03RLL : Box := [(16506554754733027,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR03RLR : Box := [(16506554754733027,18864634005409174),(360786125353450453,367860363105478894),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388)]
def boxR03RRL : Box := [(16506554754733027,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388)]
def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR03RRR : Box := [(16506554754733027,18864634005409174),(360786125353450453,367860363105478894),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388)]
def boxR04 : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,8610882487532388)]
def boxR04L : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,8610882487532388)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,8610882487532388)]
def boxR04RL : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def boxR04RLL : Box := [(16506554754733027,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done
def boxR04RLR : Box := [(16506554754733027,18864634005409174),(360786125353450453,367860363105478894),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8, 4]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal)) .terminal)⟩] (.branch (0,0) .done (.branch (1,0) .done .done))
def boxR04RR : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03RLL,boxR03RLL),(ruleR03RLR,boxR03RLR),(ruleR03RRL,boxR03RRL),(ruleR04L,boxR04L),(ruleR04RLL,boxR04RLL),(ruleR04RLR,boxR04RLR),(ruleR04RR,boxR04RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((798,828,2,0),boxR00),((798,828,3,0),boxR01),((798,828,4,0),boxR02),((798,828,5,0),boxR03),((798,828,6,0),boxR04)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((798,828,0,0),boxR03RRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 798 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 798 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 798 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 798 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (798,828,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (798,828,3,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (798,828,4,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)
theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)
theorem exactR03RRR : native3View.lookup (798,828,0,0) = some boxR03RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(798,828,0,0),boxR03RRR,exactR03RRR,hit⟩
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (798,828,5,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)
theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (798,828,6,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
end FifthStrict.CloudMiddle.Native3P0798B001
