import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0064B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR00L : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨44498072076808704,[5, 1, 7, 4, 0]⟩,.terminal⟩,⟨⟨27559521961119232,[5, 2, 1, 7, 0]⟩,.terminal⟩] .done
def boxR00R : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR00RL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR00RLL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]
def boxR00RLR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def boxR00RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨44498072076808704,[5, 1, 7, 4, 0]⟩,.terminal⟩,⟨⟨27559521961119232,[5, 2, 1, 7, 0]⟩,.terminal⟩] .done
def boxR01 : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR01L : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨44498072076808704,[5, 1, 7, 4, 0]⟩,.terminal⟩,⟨⟨27559521961119232,[5, 2, 1, 7, 0]⟩,.terminal⟩] .done
def boxR01R : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR01RL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨44498072076808704,[5, 1, 7, 4, 0]⟩,.terminal⟩,⟨⟨27559521961119232,[5, 2, 1, 7, 0]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RR,boxR00RR),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((64,72,0,0),boxR00),((64,72,1,0),boxR01)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((64,72,0,0),boxR00RLL),((64,72,1,0),boxR00RLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 64 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 64 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 64 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 64 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem exactR00RLL : native3View.lookup (64,72,0,0) = some boxR00RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(64,72,0,0),boxR00RLL,exactR00RLL,hit⟩
theorem exactR00RLR : native3View.lookup (64,72,1,0) = some boxR00RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(64,72,1,0),boxR00RLR,exactR00RLR,hit⟩
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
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
theorem source_R00 : hybridView.lookup (64,72,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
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
theorem source_R01 : hybridView.lookup (64,72,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
end FifthStrict.CloudMiddle.Native3P0064B000
