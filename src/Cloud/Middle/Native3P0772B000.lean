import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0772B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]
def boxR00L : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]
def boxR00LL : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR00LLL : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR00LLR : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR00LR : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def boxR00LRL : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done
def boxR00LRR : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def boxR00R : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨45216695609063424,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨26840898428864512,[2, 1, 8, 4, 5, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]
def boxR01L : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]
def boxR01LL : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]
def boxR01LLL : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR01LLR : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def boxR01LR : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]
def boxR01LRL : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR01LRR : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def boxR01R : Box := [(9432317002704587,18864634005409174),(353711887601422013,360786125353450453),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨45216695609063424,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨26840898428864512,[2, 1, 8, 4, 5, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LRL,boxR00LRL),(ruleR00R,boxR00R),(ruleR01R,boxR01R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((772,118,0,0),boxR00),((772,118,1,0),boxR01)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((772,118,0,0),boxR00LLL),((772,118,1,0),boxR00LLR),((772,118,2,0),boxR00LRR),((772,118,3,0),boxR01LLL),((772,118,4,0),boxR01LLR),((772,118,5,0),boxR01LRL),((772,118,6,0),boxR01LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 772 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 772 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 772 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 772 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem exactR00LLL : native3View.lookup (772,118,0,0) = some boxR00LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(772,118,0,0),boxR00LLL,exactR00LLL,hit⟩
theorem exactR00LLR : native3View.lookup (772,118,1,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(772,118,1,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)
theorem exactR00LRR : native3View.lookup (772,118,2,0) = some boxR00LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(772,118,2,0),boxR00LRR,exactR00LRR,hit⟩
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (772,118,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem exactR01LLL : native3View.lookup (772,118,3,0) = some boxR01LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(772,118,3,0),boxR01LLL,exactR01LLL,hit⟩
theorem exactR01LLR : native3View.lookup (772,118,4,0) = some boxR01LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(772,118,4,0),boxR01LLR,exactR01LLR,hit⟩
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem exactR01LRL : native3View.lookup (772,118,5,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(772,118,5,0),boxR01LRL,exactR01LRL,hit⟩
theorem exactR01LRR : native3View.lookup (772,118,6,0) = some boxR01LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(772,118,6,0),boxR01LRR,exactR01LRR,hit⟩
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (772,118,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
end FifthStrict.CloudMiddle.Native3P0772B000
