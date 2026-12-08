import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0386B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-20319213256828757,-10878787173485114),(-5746866943382098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def boxR00L : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-20319213256828757,-10878787173485114),(-5746866943382098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR00R : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-20319213256828757,-10878787173485114),(-5746866943382098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def boxR00RL : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-20319213256828757,-10878787173485114),(-5746866943382098,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 2, 5, 1, 6, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR00RR : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-20319213256828757,-10878787173485114),(-5746866943382098,0),(-8159090380113836,-5439393586742557),(5381801554707742,6458161865649291)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR01 : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-16318180760227671,-11010438559520228),(-1415755181739892,0),(-16416950104375458,-10878787173485114),(-6304784394435801,-2730527410043149),(-8159090380113836,-5439393586742557),(4305441243766194,5477891076933261)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 2, 5, 1, 6, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-16318180760227671,-12618020424076308),(-1338284621237834,0),(-14576219409126199,-10878787173485114),(-7291648453006302,-4905750177392410),(-8159090380113836,-5439393586742557),(4305441243766194,5049223332305389)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 2, 1, 6, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01,boxR01),(ruleR02,boxR02)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((386,1964,1,0),boxR00),((386,1964,3,0),boxR01),((386,1964,5,0),boxR02)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 386 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 386 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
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
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (386,1964,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (386,1964,3,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (386,1964,5,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
end FifthStrict.CloudMiddle.LateFirstP0386B002
