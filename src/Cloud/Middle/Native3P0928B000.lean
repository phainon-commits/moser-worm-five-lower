import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0928B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR00L : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR00LL : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] .done
def boxR00LR : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR00RL : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] .done
def boxR00RR : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR01L : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR01LL : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done
def boxR01LR : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR01RL : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done
def boxR01RR : Box := [(0,18864634005409174),(367860363105478894,396157314113592655),(169781706048682566,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR02L : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR02LL : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done
def boxR02LR : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR02LRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR02LRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR02R : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR02RL : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done
def boxR02RR : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR02RRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 7, 1, 3, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done) .done)
def boxR02RRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,367860363105478894),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR03 : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR03L : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR03LL : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done
def boxR03LR : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR03LRL : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]
def boxR03LRR : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR03R : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR03RL : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done
def boxR03RR : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR03RRL : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]
def boxR03RRR : Box := [(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 7, 1, 8, 10, 11]⟩,(.cut 1 6 true (.side 9 true) (.cut 3 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LR,boxR00LR),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01LL,boxR01LL),(ruleR01LR,boxR01LR),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR),(ruleR02LL,boxR02LL),(ruleR02LRL,boxR02LRL),(ruleR02RL,boxR02RL),(ruleR02RRL,boxR02RRL),(ruleR03LL,boxR03LL),(ruleR03RL,boxR03RL),(ruleR03RRR,boxR03RRR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((928,28,0,0),boxR00),((928,28,1,0),boxR01),((928,93,0,0),boxR02),((928,93,1,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((928,93,0,0),boxR02LRR),((928,93,1,0),boxR02RRR),((928,93,2,0),boxR03LRL),((928,93,3,0),boxR03LRR),((928,93,4,0),boxR03RRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 928 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 928 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 928 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 928 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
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
theorem source_R00 : hybridView.lookup (928,28,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (928,28,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)
theorem exactR02LRR : native3View.lookup (928,93,0,0) = some boxR02LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(928,93,0,0),boxR02LRR,exactR02LRR,hit⟩
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)
theorem exactR02RRR : native3View.lookup (928,93,1,0) = some boxR02RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(928,93,1,0),boxR02RRR,exactR02RRR,hit⟩
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (928,93,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem exactR03LRL : native3View.lookup (928,93,2,0) = some boxR03LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(928,93,2,0),boxR03LRL,exactR03LRL,hit⟩
theorem exactR03LRR : native3View.lookup (928,93,3,0) = some boxR03LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(928,93,3,0),boxR03LRR,exactR03LRR,hit⟩
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)
theorem exactR03RRL : native3View.lookup (928,93,4,0) = some boxR03RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(928,93,4,0),boxR03RRL,exactR03RRL,hit⟩
theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (928,93,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0928B000
