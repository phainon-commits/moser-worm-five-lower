import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0384B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR00L : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR00LL : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR00LLL : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR00LLR : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR00LR : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR00RL : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR00RLL : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR00RLR : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR00RR : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR01L : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR01LL : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR01LLL : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01LLR : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR01RL : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR01RLL : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01RLR : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 10]⟩,.terminal⟩] .done
def boxR01RR : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LR,boxR00LR),(ruleR00RLL,boxR00RLL),(ruleR00RLR,boxR00RLR),(ruleR00RR,boxR00RR),(ruleR01LLL,boxR01LLL),(ruleR01LLR,boxR01LLR),(ruleR01LR,boxR01LR),(ruleR01RLL,boxR01RLL),(ruleR01RLR,boxR01RLR),(ruleR01RR,boxR01RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((384,1227,0,0),boxR00),((384,1227,1,0),boxR01)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((384,1227,0,0),boxR00LLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 384 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 384 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 384 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 384 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem exactR00LLR : native3View.lookup (384,1227,0,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(384,1227,0,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)
theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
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
theorem source_R00 : hybridView.lookup (384,1227,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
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
theorem source_R01 : hybridView.lookup (384,1227,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
end FifthStrict.CloudMiddle.Native3P0384B003
