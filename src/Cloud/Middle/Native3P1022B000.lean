import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P1022B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]
def boxR00L : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]
def boxR00LL : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,8610882487532388)]
def boxR00LLL : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,8610882487532388)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR00LLR : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,8610882487532388)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done
def boxR00LR : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]
def boxR00LRL : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR00LRR : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 8, 10]⟩,.terminal⟩] .done
def boxR01 : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]
def boxR01L : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]
def boxR01LL : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,8610882487532388)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4, 10, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]
def boxR01LRL : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01LRR : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]
def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 4, 11]⟩,.terminal⟩] .done
def boxR01R : Box := [(0,18864634005409174),(339563412097365133,367860363105478894),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 8, 10]⟩,.terminal⟩] .done
def boxR02 : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]
def boxR02L : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]
def boxR02LL : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,8610882487532388)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 8, 10, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))
def boxR02LR : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]
def boxR02LRL : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]
def boxR02LRR : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]
def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 8, 10]⟩,.terminal⟩] .done
def boxR03 : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]
def boxR03L : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]
def boxR03LL : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,8610882487532388)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4, 10, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR03LR : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]
def boxR03LRL : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]
def boxR03LRR : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]
def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 4, 11]⟩,.terminal⟩] .done
def boxR03R : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 8, 10]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LLR,boxR00LLR),(ruleR00LRL,boxR00LRL),(ruleR00LRR,boxR00LRR),(ruleR00R,boxR00R),(ruleR01LL,boxR01LL),(ruleR01LRL,boxR01LRL),(ruleR01LRR,boxR01LRR),(ruleR01R,boxR01R),(ruleR02LL,boxR02LL),(ruleR02LRR,boxR02LRR),(ruleR02R,boxR02R),(ruleR03LL,boxR03LL),(ruleR03LRR,boxR03LRR),(ruleR03R,boxR03R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((1022,2,0,0),boxR00),((1022,2,1,0),boxR01),((1022,2,2,0),boxR02),((1022,2,3,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((1022,2,0,0),boxR02LRL),((1022,2,1,0),boxR03LRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 1022 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 1022 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 1022 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 1022 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (1022,2,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)
theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)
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
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (1022,2,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem exactR02LRL : native3View.lookup (1022,2,0,0) = some boxR02LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1022,2,0,0),boxR02LRL,exactR02LRL,hit⟩
theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 4 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (1022,2,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem exactR03LRL : native3View.lookup (1022,2,1,0) = some boxR03LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(1022,2,1,0),boxR03LRL,exactR03LRL,hit⟩
theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 4 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (1022,2,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P1022B000
