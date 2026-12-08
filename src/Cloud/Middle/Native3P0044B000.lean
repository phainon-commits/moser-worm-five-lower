import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0044B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(0,28296951008113761),(14148475504056880,21222713256085320),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(0,21757574346970226),(0,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]
def boxR00L : Box := [(0,9432317002704587),(0,28296951008113761),(14148475504056880,21222713256085320),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(0,10878787173485113),(0,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 7, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(0,9432317002704587),(0,28296951008113761),(14148475504056880,21222713256085320),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(0,9432317002704587),(0,28296951008113761),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,21757574346970226),(0,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]
def boxR01L : Box := [(0,9432317002704587),(0,28296951008113761),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,10878787173485113),(0,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]
def boxR01LL : Box := [(0,9432317002704587),(0,28296951008113761),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)
def boxR01LR : Box := [(0,9432317002704587),(0,28296951008113761),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 4, 8, 0]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(0,9432317002704587),(0,28296951008113761),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done))
def boxR02 : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,21757574346970226),(0,17221764975064777),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def boxR02L : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,10878787173485113),(0,17221764975064777),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def boxR02LL : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 7, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)
def boxR02LR : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 7, 8]⟩,.terminal⟩] .done
def boxR02R : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,17221764975064777),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 7, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done))
def boxR03 : Box := [(0,18864634005409174),(0,28296951008113761),(0,14148475504056880),(-21757574346970227,0),(8610882487532388,12916323731298582),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def boxR03L : Box := [(0,18864634005409174),(0,28296951008113761),(0,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(0,18864634005409174),(0,28296951008113761),(0,14148475504056880),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def boxR03RL : Box := [(0,18864634005409174),(0,28296951008113761),(0,14148475504056880),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,10878787173485113),(0,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def boxR03RLL : Box := [(0,18864634005409174),(0,28296951008113761),(0,14148475504056880),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)
def boxR03RLR : Box := [(0,18864634005409174),(0,28296951008113761),(0,14148475504056880),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 4, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,0) (.branch (2,3) .done (.branch (0,0) .done .done)) .done) .done))
def boxR03RR : Box := [(0,18864634005409174),(0,28296951008113761),(0,14148475504056880),(-10878787173485114,0),(8610882487532388,12916323731298582),(10878787173485113,21757574346970226),(0,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(0,14148475504056880),(-21757574346970227,0),(8610882487532388,12916323731298582),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def boxR04L : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(0,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(0,14148475504056880),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def boxR04RL : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(0,14148475504056880),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,10878787173485113),(0,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def boxR04RLL : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(0,14148475504056880),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 4, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR04RLR : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(0,14148475504056880),(-10878787173485114,0),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def boxR04RR : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(0,14148475504056880),(-10878787173485114,0),(8610882487532388,12916323731298582),(10878787173485113,21757574346970226),(0,17221764975064777),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01LL,boxR01LL),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R),(ruleR02LL,boxR02LL),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03RLL,boxR03RLL),(ruleR03RLR,boxR03RLR),(ruleR03RR,boxR03RR),(ruleR04L,boxR04L),(ruleR04RLL,boxR04RLL),(ruleR04RR,boxR04RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((44,336,0,0),boxR00),((44,336,1,0),boxR01),((44,478,0,0),boxR02),((44,520,0,0),boxR03),((44,520,1,0),boxR04)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((44,520,0,0),boxR04RLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 44 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 44 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 44 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 44 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (44,336,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (44,336,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (44,478,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)
theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (44,520,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)
theorem exactR04RLR : native3View.lookup (44,520,0,0) = some boxR04RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(44,520,0,0),boxR04RLR,exactR04RLR,hit⟩
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)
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
theorem source_R04 : hybridView.lookup (44,520,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
end FifthStrict.CloudMiddle.Native3P0044B000
