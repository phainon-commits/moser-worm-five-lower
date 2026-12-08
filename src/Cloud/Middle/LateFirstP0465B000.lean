import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0465B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8157289300550857,0),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-5995335939143681,0)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8157289300550857,0),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-5995335939143681,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8157289300550857,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-5995335939143681,0)]
def boxR00RL : Box := [(56593902016227524,75458536021636699),(208690013684838987,210458573122846097),(212227132560853208,226375608064910089),(0,5439393586742556),(-8157289300550857,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-5995335939143681,0)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR00RR : Box := [(56593902016227524,75458536021636699),(210458573122846097,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8157289300550857,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-5995335939143681,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 12, 9, 1, 6, 4, 10]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done .done))
def boxR01 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]
def boxR01L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,10878787173485113),(-8610882487532389,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 9, 1, 6, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]
def boxR02L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,10878787173485113),(-8610882487532389,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR02R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]
def boxR02RL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR02RR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]
def boxR02RRL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-1359848396685640,-679924198342820),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]
def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR02RRR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]
def boxR02RRRL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]
def boxR02RRRLL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-679924198342820,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-8610882487532389,0)]
def ruleR02RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR02RRRLR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]
def boxR02RRRLRL : Box := [(56593902016227524,75458536021636699),(208690013684838987,210458573122846097),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]
def ruleR02RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR02RRRLRR : Box := [(56593902016227524,75458536021636699),(210458573122846097,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]
def boxR02RRRLRRL : Box := [(56593902016227524,75458536021636699),(210458573122846097,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]
def ruleR02RRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 9, 1, 3, 6, 10]⟩,(.cut 2 7 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done
def boxR02RRRLRRR : Box := [(56593902016227524,75458536021636699),(210458573122846097,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4305441243766195,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]
def ruleR02RRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 1 4 true (.side 8 true) .terminal (.cut 4 7 true (.side 10 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal)))⟩] .done
def boxR02RRRR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0)]
def ruleR02RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RRL,boxR02RRL),(ruleR02RRRLL,boxR02RRRLL),(ruleR02RRRLRL,boxR02RRRLRL),(ruleR02RRRLRRL,boxR02RRRLRRL),(ruleR02RRRLRRR,boxR02RRRLRRR),(ruleR02RRRR,boxR02RRRR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((465,70,0,0),boxR00),((465,70,1,0),boxR01),((465,70,3,0),boxR02)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 465 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 465 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (465,70,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (465,70,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit
theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit
theorem geometryR02RRRLL : EfficientHigh.check ruleR02RRRLL boxR02RRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLL boxR02RRRLL).symm.trans geometryR02RRRLL) hit
theorem geometryR02RRRLRL : EfficientHigh.check ruleR02RRRLRL boxR02RRRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRL boxR02RRRLRL).symm.trans geometryR02RRRLRL) hit
theorem geometryR02RRRLRRL : EfficientHigh.check ruleR02RRRLRRL boxR02RRRLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRRL boxR02RRRLRRL).symm.trans geometryR02RRRLRRL) hit
theorem geometryR02RRRLRRR : EfficientHigh.check ruleR02RRRLRRR boxR02RRRLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLRRR boxR02RRRLRRR).symm.trans geometryR02RRRLRRR) hit
theorem areaR02RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLRR 4 hit with left | right
  · exact areaR02RRRLRRL p w left
  · exact areaR02RRRLRRR p w right
theorem areaR02RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLR 1 hit with left | right
  · exact areaR02RRRLRL p w left
  · exact areaR02RRRLRR p w right
theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRL 6 hit with left | right
  · exact areaR02RRRLL p w left
  · exact areaR02RRRLR p w right
theorem geometryR02RRRR : EfficientHigh.check ruleR02RRRR boxR02RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRR boxR02RRRR).symm.trans geometryR02RRRR) hit
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 7 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (465,70,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
end FifthStrict.CloudMiddle.LateFirstP0465B000
