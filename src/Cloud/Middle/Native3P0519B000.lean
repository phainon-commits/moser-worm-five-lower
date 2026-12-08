import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0519B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(311266461089251372,339563412097365133),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00L : Box := [(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00LL : Box := [(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00LLL : Box := [(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR00LLR : Box := [(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR00LR : Box := [(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00LRL : Box := [(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR00LRR : Box := [(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 5, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)
def boxR00R : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00RL : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00RLL : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR00RLR : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR00RR : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00RRL : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR00RRR : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR01 : Box := [(9432317002704587,14148475504056880),(311266461089251372,339563412097365133),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR01L : Box := [(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR01RL : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 8, 5, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done)
def boxR01RR : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 5, 0]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LRR,boxR00LRR),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((519,37,0,0),boxR00),((519,37,1,0),boxR01)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((519,37,0,0),boxR00LLL),((519,37,1,0),boxR00LLR),((519,37,2,0),boxR00LRL),((519,37,3,0),boxR00RLL),((519,37,4,0),boxR00RLR),((519,37,5,0),boxR00RRL),((519,37,6,0),boxR00RRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 519 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 519 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 519 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 519 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem exactR00LLL : native3View.lookup (519,37,0,0) = some boxR00LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(519,37,0,0),boxR00LLL,exactR00LLL,hit⟩
theorem exactR00LLR : native3View.lookup (519,37,1,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(519,37,1,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem exactR00LRL : native3View.lookup (519,37,2,0) = some boxR00LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(519,37,2,0),boxR00LRL,exactR00LRL,hit⟩
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem exactR00RLL : native3View.lookup (519,37,3,0) = some boxR00RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(519,37,3,0),boxR00RLL,exactR00RLL,hit⟩
theorem exactR00RLR : native3View.lookup (519,37,4,0) = some boxR00RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(519,37,4,0),boxR00RLR,exactR00RLR,hit⟩
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem exactR00RRL : native3View.lookup (519,37,5,0) = some boxR00RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(519,37,5,0),boxR00RRL,exactR00RRL,hit⟩
theorem exactR00RRR : native3View.lookup (519,37,6,0) = some boxR00RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(519,37,6,0),boxR00RRR,exactR00RRR,hit⟩
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (519,37,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (519,37,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
end FifthStrict.CloudMiddle.Native3P0519B000
