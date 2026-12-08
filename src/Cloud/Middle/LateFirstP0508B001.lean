import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0508B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def boxR00L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def boxR00RL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00RR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def boxR00RRL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00RRR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6]⟩,.terminal⟩] .done
def boxR01 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def boxR01L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6]⟩,.terminal⟩] .done
def boxR02 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(825612854056486,4675598222035269),(16318180760227669,21757574346970226),(8610882487532388,9799948081308660),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def boxR02L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(825612854056486,4675598222035269),(16318180760227669,21757574346970226),(8610882487532388,9799948081308660),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(825612854056486,4675598222035269),(16318180760227669,21757574346970226),(8610882487532388,9799948081308660),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def boxR02RL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(825612854056486,4675598222035269),(16318180760227669,21757574346970226),(8610882487532388,9799948081308660),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR02RR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(825612854056486,4675598222035269),(16318180760227669,21757574346970226),(8610882487532388,9799948081308660),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 5, 6]⟩,.terminal⟩] .done
def boxR03 : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(0,2929071301775554),(10878787173485113,16318180760227669),(619893467109784,4305441243766194),(5439393586742556,6799241983428195),(-2152720621883098,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨34678161152558080,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨31359701021104640,[0, 2, 3, 9, 4]⟩,.terminal⟩,⟨⟨6019731864265216,[0, 2, 12, 3, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(0,1179039625338073),(141484755040568805,148558992792597245),(224607048626902978,226375608064910089),(19037877553598947,21757574346970226),(4305441243766194,7066794892538769),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RRL,boxR00RRL),(ruleR00RRR,boxR00RRR),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RR,boxR02RR),(ruleR03,boxR03),(ruleR04,boxR04)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((508,58,16,0),boxR00),((508,58,17,0),boxR01),((508,58,18,0),boxR02),((508,73,10,0),boxR03),((508,89,0,0),boxR04)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 508 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 508 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit
theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit
theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (508,58,16,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (508,58,17,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (508,58,18,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (508,73,10,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (508,89,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
end FifthStrict.CloudMiddle.LateFirstP0508B001
