import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0608B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(233449845816938529,240524083568966969),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,0)]
def boxR00L : Box := [(66026219018932111,75458536021636699),(233449845816938529,240524083568966969),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 5]⟩,.terminal⟩] .done
def boxR00R : Box := [(66026219018932111,75458536021636699),(233449845816938529,240524083568966969),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 5]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(66026219018932111,75458536021636699),(233449845816938529,240524083568966969),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,0)]
def boxR01L : Box := [(66026219018932111,75458536021636699),(233449845816938529,240524083568966969),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 5]⟩,.terminal⟩] .done
def boxR01R : Box := [(66026219018932111,75458536021636699),(233449845816938529,240524083568966969),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,0),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(66026219018932111,75458536021636699),(233449845816938529,240524083568966969),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,0)]
def boxR02L : Box := [(66026219018932111,75458536021636699),(233449845816938529,240524083568966969),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 5]⟩,.terminal⟩] .done
def boxR02R : Box := [(66026219018932111,75458536021636699),(233449845816938529,240524083568966969),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,0)]
def boxR02RL : Box := [(66026219018932111,75458536021636699),(233449845816938529,240524083568966969),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,0)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 5, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR02RR : Box := [(66026219018932111,75458536021636699),(233449845816938529,240524083568966969),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,0)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RR,boxR02RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((608,122,1,0),boxR00),((608,122,2,0),boxR01),((608,122,3,0),boxR02)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart hybridView 608 batchLook_hybridView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 608 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (608,122,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (608,122,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)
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
theorem source_R02 : hybridView.lookup (608,122,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
end FifthStrict.CloudMiddle.Native3P0608B000
