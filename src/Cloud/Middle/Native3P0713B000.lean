import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0713B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(-17221764975064777,0),(-43515148693940453,-21757574346970227),(-8610882487532389,0)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(-10878787173485114,0),(-17221764975064777,0),(-43515148693940453,-21757574346970227),(-8610882487532389,0)]
def boxR00LL : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(-10878787173485114,0),(-17221764975064777,0),(-43515148693940453,-32636361520455340),(-8610882487532389,0)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 7, 1, 3, 4, 10]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(-10878787173485114,0),(-17221764975064777,0),(-32636361520455340,-21757574346970227),(-8610882487532389,0)]
def boxR00LRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(-17221764975064777,0),(-32636361520455340,-21757574346970227),(-8610882487532389,0)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done))
def boxR00LRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(-17221764975064777,0),(-32636361520455340,-21757574346970227),(-8610882487532389,0)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(-17221764975064777,0),(-43515148693940453,-21757574346970227),(-8610882487532389,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)
def boxR01 : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(-8610882487532389,0)]
def boxR01L : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 12, 9, 1, 3, 4, 10]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)
def boxR01R : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR01RL : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR01RLL : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 1, 3, 4, 10, 11]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done
def boxR01RLR : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 4]⟩,.terminal⟩] .done
def boxR01RR : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 3, 10]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(-8610882487532389,0)]
def boxR02L : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 9, 1, 3, 4, 10]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
def boxR02R : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 4, 10, 11]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))
def boxR03 : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-8610882487532389,0)]
def boxR03L : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 12, 9, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 3 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)) .done)
def boxR03R : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 3, 4, 11]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LRL,boxR00LRL),(ruleR00LRR,boxR00LRR),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01RLL,boxR01RLL),(ruleR01RLR,boxR01RLR),(ruleR01RR,boxR01RR),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03R,boxR03R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((713,103,0,0),boxR00),((713,103,1,0),boxR01),((713,103,2,0),boxR02),((713,103,3,0),boxR03)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart hybridView 713 batchLook_hybridView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 713 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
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
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (713,103,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 4 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (713,103,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (713,103,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (713,103,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0713B000
