import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0112B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def boxR00LL : Box := [(56593902016227524,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨37118574893038592,[0, 5, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14013710790449664,[0, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨4486700111874816,[0, 2, 1, 7]⟩,.terminal⟩,⟨⟨7348895023684352,[0, 5, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9089713218880512,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR00LR : Box := [(56593902016227524,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def boxR00LRL : Box := [(56593902016227524,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def boxR00LRR : Box := [(56593902016227524,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def boxR00R : Box := [(56593902016227524,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨37118574893038592,[0, 5, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14013710790449664,[0, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨4486700111874816,[0, 2, 1, 7]⟩,.terminal⟩,⟨⟨7348895023684352,[0, 5, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9089713218880512,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00R,boxR00R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((112,47,0,0),boxR00)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((112,47,0,0),boxR00LRL),((112,47,1,0),boxR00LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 112 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 112 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 112 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 112 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem exactR00LRL : native3View.lookup (112,47,0,0) = some boxR00LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(112,47,0,0),boxR00LRL,exactR00LRL,hit⟩
theorem exactR00LRR : native3View.lookup (112,47,1,0) = some boxR00LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(112,47,1,0),boxR00LRR,exactR00LRR,hit⟩
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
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
theorem source_R00 : hybridView.lookup (112,47,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
end FifthStrict.CloudMiddle.Native3P0112B000
