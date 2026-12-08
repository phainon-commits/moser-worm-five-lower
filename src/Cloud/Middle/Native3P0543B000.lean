import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0543B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(0,28296951008113761),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,17221764975064777)]
def boxR00L : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(0,28296951008113761),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]
def boxR00LL : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(0,14148475504056880),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]
def boxR00LLL : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(0,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]
def boxR00LLR : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]
def boxR00LR : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done
def boxR00R : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(0,28296951008113761),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LR,boxR00LR),(ruleR00R,boxR00R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((543,307,0,0),boxR00)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((543,307,0,0),boxR00LLL),((543,307,1,0),boxR00LLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 543 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 543 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 543 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 543 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem exactR00LLL : native3View.lookup (543,307,0,0) = some boxR00LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(543,307,0,0),boxR00LLL,exactR00LLL,hit⟩
theorem exactR00LLR : native3View.lookup (543,307,1,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(543,307,1,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (543,307,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
end FifthStrict.CloudMiddle.Native3P0543B000
