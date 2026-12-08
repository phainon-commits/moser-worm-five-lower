import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0651B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR00L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR00LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR00LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 5, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR00LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def boxR00RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 5, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)
def boxR00RR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 4, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LLR,boxR00LLR),(ruleR00LR,boxR00LR),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((651,324,3,0),boxR00)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart hybridView 651 batchLook_hybridView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 651 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (651,324,3,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
end FifthStrict.CloudMiddle.Native3P0651B002
