import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0526B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(0,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]
def boxR00L : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(0,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(0,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]
def boxR00RL : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(0,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00RLL : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00RLR : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00RR : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(0,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done)
def boxR01 : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(28296951008113761,56593902016227522),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]
def boxR01L : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(28296951008113761,56593902016227522),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨2485257044418304,[0, 7, 8, 1, 5, 6]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40997245134714624,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24357880132799488,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨4217211725995520,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(28296951008113761,56593902016227522),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]
def boxR01RL : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(28296951008113761,56593902016227522),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR01RLL : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(28296951008113761,42445426512170641),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR01RLR : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(42445426512170641,56593902016227522),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done
def boxR01RR : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(28296951008113761,56593902016227522),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 3 5 true (.side 11 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (0,0) .done .done) .done)
def boxR02 : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,28296951008113761),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]
def boxR02L : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]
def boxR02LL : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨29161108419770112,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨29161108419769856,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨13735377198387968,[0, 7, 1, 5]⟩,.terminal⟩] .done
def boxR02LR : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]
def boxR02LRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]
def boxR02LRR : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]
def boxR02R : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 5, 4, 6, 12]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (0,1) .done (.branch (1,1) .done .done)) .done) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RR,boxR00RR),(ruleR01L,boxR01L),(ruleR01RLR,boxR01RLR),(ruleR01RR,boxR01RR),(ruleR02LL,boxR02LL),(ruleR02R,boxR02R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((526,35,0,0),boxR00),((526,35,1,0),boxR01),((526,43,0,0),boxR02)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((526,35,0,0),boxR00RLL),((526,35,1,0),boxR00RLR),((526,35,2,0),boxR01RLL),((526,43,0,0),boxR02LRL),((526,43,1,0),boxR02LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 526 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 526 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 526 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 526 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem exactR00RLL : native3View.lookup (526,35,0,0) = some boxR00RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(526,35,0,0),boxR00RLL,exactR00RLL,hit⟩
theorem exactR00RLR : native3View.lookup (526,35,1,0) = some boxR00RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(526,35,1,0),boxR00RLR,exactR00RLR,hit⟩
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (526,35,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem exactR01RLL : native3View.lookup (526,35,2,0) = some boxR01RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(526,35,2,0),boxR01RLL,exactR01RLL,hit⟩
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (526,35,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem exactR02LRL : native3View.lookup (526,43,0,0) = some boxR02LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(526,43,0,0),boxR02LRL,exactR02LRL,hit⟩
theorem exactR02LRR : native3View.lookup (526,43,1,0) = some boxR02LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(526,43,1,0),boxR02LRR,exactR02LRR,hit⟩
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (526,43,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
end FifthStrict.CloudMiddle.Native3P0526B000
