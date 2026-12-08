import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0481B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def boxR00L : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 2, 1, 3, 6, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def boxR00RL : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 2, 8, 1, 3, 6, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR00RR : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6]⟩,.terminal⟩] .done
def boxR01 : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR01L : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 2, 1, 3, 5, 6, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def boxR01RL : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 2, 1, 3, 6, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01RR : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 3, 5, 6, 10]⟩,(.rotate 1 .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((481,1177,1,0),boxR00),((481,1186,0,0),boxR01)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart hybridView 481 batchLook_hybridView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 481 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (481,1177,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (481,1186,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
end FifthStrict.CloudMiddle.Native3P0481B004
