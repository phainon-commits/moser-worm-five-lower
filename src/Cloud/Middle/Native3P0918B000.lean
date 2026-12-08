import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0918B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(208690013684838987,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,17221764975064777)]
def boxR00L : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(208690013684838987,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR00LL : Box := [(0,9432317002704587),(339563412097365133,353711887601422013),(208690013684838987,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR00LLL : Box := [(0,9432317002704587),(339563412097365133,353711887601422013),(208690013684838987,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR00LLR : Box := [(0,9432317002704587),(339563412097365133,353711887601422013),(208690013684838987,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR00LR : Box := [(0,9432317002704587),(353711887601422013,367860363105478894),(208690013684838987,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR00LRL : Box := [(0,9432317002704587),(353711887601422013,367860363105478894),(208690013684838987,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR00LRR : Box := [(0,9432317002704587),(353711887601422013,367860363105478894),(208690013684838987,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR00R : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(208690013684838987,212227132560853208),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 10, 11]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00R,boxR00R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((918,20,0,0),boxR00)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((918,20,0,0),boxR00LLL),((918,20,1,0),boxR00LLR),((918,20,2,0),boxR00LRL),((918,20,3,0),boxR00LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 918 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 918 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 918 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 918 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem exactR00LLL : native3View.lookup (918,20,0,0) = some boxR00LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(918,20,0,0),boxR00LLL,exactR00LLL,hit⟩
theorem exactR00LLR : native3View.lookup (918,20,1,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(918,20,1,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem exactR00LRL : native3View.lookup (918,20,2,0) = some boxR00LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(918,20,2,0),boxR00LRL,exactR00LRL,hit⟩
theorem exactR00LRR : native3View.lookup (918,20,3,0) = some boxR00LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(918,20,3,0),boxR00LRR,exactR00LRR,hit⟩
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (918,20,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
end FifthStrict.CloudMiddle.Native3P0918B000
