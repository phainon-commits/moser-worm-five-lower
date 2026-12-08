import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0339B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,10878787173485113),(0,17221764975064777)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]
def boxR00LL : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,14148475504056880),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]
def boxR00LLL : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,14148475504056880),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR00LLR : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 11, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-8610882487532389,0),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,10878787173485113),(0,17221764975064777)]
def boxR01L : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-8610882487532389,0),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,10878787173485113),(0,8610882487532388)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-8610882487532389,0),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1, 11, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(0,17221764975064777)]
def boxR02L : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(0,8610882487532388)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 11]⟩,.terminal⟩] (.branch (2,3) (.branch (0,1) .done (.branch (2,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)) .done)
def boxR02R : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 10, 11, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-8610882487532389,0),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(0,17221764975064777)]
def boxR03L : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-8610882487532389,0),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(0,8610882487532388)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 11, 4]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(0,28296951008113761),(10878787173485113,21757574346970226),(-8610882487532389,0),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1, 10, 11, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LLR,boxR00LLR),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03R,boxR03R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((339,61,0,0),boxR00),((339,61,1,0),boxR01),((339,61,2,0),boxR02),((339,61,3,0),boxR03)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart hybridView 339 batchLook_hybridView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 339 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (339,61,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (339,61,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (339,61,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (339,61,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0339B000
