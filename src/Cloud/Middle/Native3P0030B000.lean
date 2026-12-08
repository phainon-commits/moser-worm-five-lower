import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0030B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(0,28296951008113761),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,17221764975064777)]
def boxR00L : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(0,28296951008113761),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]
def boxR00LL : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(0,14148475504056880),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]
def boxR00LLL : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 7, 4, 8, 0]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR00LLR : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]
def boxR00LR : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]
def boxR00LRL : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]
def boxR00LRR : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 4, 8]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)
def boxR00R : Box := [(0,9432317002704587),(7074237752028440,14148475504056880),(0,28296951008113761),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)
def boxR01 : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(0,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]
def boxR01L : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(0,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR01LL : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(0,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR01LLL : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR01LLR : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(0,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR01LR : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR01LRL : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR01LRR : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR01R : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(0,28296951008113761),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LRR,boxR00LRR),(ruleR00R,boxR00R),(ruleR01R,boxR01R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((30,58,0,0),boxR00),((30,112,0,0),boxR01)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((30,58,0,0),boxR00LLR),((30,58,1,0),boxR00LRL),((30,112,0,0),boxR01LLL),((30,112,1,0),boxR01LLR),((30,112,2,0),boxR01LRL),((30,112,3,0),boxR01LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 30 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 30 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 30 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 30 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem exactR00LLR : native3View.lookup (30,58,0,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(30,58,0,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem exactR00LRL : native3View.lookup (30,58,1,0) = some boxR00LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(30,58,1,0),boxR00LRL,exactR00LRL,hit⟩
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (30,58,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem exactR01LLL : native3View.lookup (30,112,0,0) = some boxR01LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(30,112,0,0),boxR01LLL,exactR01LLL,hit⟩
theorem exactR01LLR : native3View.lookup (30,112,1,0) = some boxR01LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(30,112,1,0),boxR01LLR,exactR01LLR,hit⟩
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem exactR01LRL : native3View.lookup (30,112,2,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(30,112,2,0),boxR01LRL,exactR01LRL,hit⟩
theorem exactR01LRR : native3View.lookup (30,112,3,0) = some boxR01LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(30,112,3,0),boxR01LRR,exactR01LRR,hit⟩
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (30,112,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
end FifthStrict.CloudMiddle.Native3P0030B000
