import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0237B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]
def boxR00L : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,10878787173485113),(10763603109415485,11839963420357033),(-5439393586742557,0),(-2152720621883098,0)]
def boxR00LL : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,222838489188895868),(0,5439393586742556),(2026078679785498,8610882487532388),(0,10878787173485113),(10763603109415485,11839963420357033),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨48692718300163072,[0, 12, 1, 6, 7]⟩,.terminal⟩,⟨⟨23364875737764864,[0, 5, 1, 7]⟩,.terminal⟩] .done
def boxR00LR : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(222838489188895868,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,10878787173485113),(10763603109415485,11839963420357033),(-5439393586742557,0),(-2152720621883098,0)]
def boxR00LRL : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(222838489188895868,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,10878787173485113),(10763603109415485,11839963420357033),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨48692718300163072,[0, 12, 1, 6, 7]⟩,.terminal⟩,⟨⟨23364875737764864,[0, 5, 1, 7]⟩,.terminal⟩] .done
def boxR00LRR : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(222838489188895868,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,10878787173485113),(10763603109415485,11839963420357033),(-5439393586742557,0),(-1076360310941549,0)]
def boxR00LRRL : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(222838489188895868,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,0),(-1076360310941549,0)]
def boxR00LRRLL : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(222838489188895868,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,5439393586742556),(10763603109415485,11301783264886259),(-5439393586742557,0),(-1076360310941549,0)]
def boxR00LRRLLL : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(222838489188895868,224607048626902978),(0,5439393586742556),(2026078679785498,8610882487532388),(0,5439393586742556),(10763603109415485,11301783264886259),(-5439393586742557,0),(-1076360310941549,0)]
def ruleR00LRRLLL : FullHigh.Rule := .corner [⟨⟨48692718300163072,[0, 12, 1, 6, 7]⟩,.terminal⟩,⟨⟨23364875737764864,[0, 5, 1, 7]⟩,.terminal⟩] .done
def boxR00LRRLLR : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(224607048626902978,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,5439393586742556),(10763603109415485,11301783264886259),(-5439393586742557,0),(-1076360310941549,0)]
def boxR00LRRLLRL : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(224607048626902978,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,5439393586742556),(10763603109415485,11301783264886259),(-5439393586742557,0),(-1076360310941549,-538180155470775)]
def ruleR00LRRLLRL : FullHigh.Rule := .corner [⟨⟨48692718300163072,[0, 12, 1, 6, 7]⟩,.terminal⟩,⟨⟨23364875737764864,[0, 5, 1, 7]⟩,.terminal⟩] .done
def boxR00LRRLLRR : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(224607048626902978,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,5439393586742556),(10763603109415485,11301783264886259),(-5439393586742557,0),(-538180155470775,0)]
def boxR00LRRLLRRL : Box := [(0,9432317002704587),(81353734148327062,84890853024341283),(224607048626902978,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,5439393586742556),(10763603109415485,11301783264886259),(-5439393586742557,0),(-538180155470775,0)]
def ruleR00LRRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR00LRRLLRRR : Box := [(9432317002704587,18864634005409174),(81353734148327062,84890853024341283),(224607048626902978,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,5439393586742556),(10763603109415485,11301783264886259),(-5439393586742557,0),(-538180155470775,0)]
def ruleR00LRRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 7, 10]⟩,(.rotate 1 .terminal)⟩] .done
def boxR00LRRLR : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(222838489188895868,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,5439393586742556),(11301783264886259,11839963420357033),(-5439393586742557,0),(-1076360310941549,0)]
def ruleR00LRRLR : FullHigh.Rule := .corner [⟨⟨48692718300163072,[0, 12, 1, 6, 7]⟩,.terminal⟩,⟨⟨23364875737764864,[0, 5, 1, 7]⟩,.terminal⟩] .done
def boxR00LRRR : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(222838489188895868,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(5439393586742556,10878787173485113),(10763603109415485,11839963420357033),(-5439393586742557,0),(-1076360310941549,0)]
def ruleR00LRRR : FullHigh.Rule := .corner [⟨⟨48692718300163072,[0, 12, 1, 6, 7]⟩,.terminal⟩,⟨⟨23364875737764864,[0, 5, 1, 7]⟩,.terminal⟩] .done
def boxR00R : Box := [(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,10878787173485113),(11839963420357033,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨48692718300163072,[0, 12, 1, 6, 7]⟩,.terminal⟩,⟨⟨23364875737764864,[0, 5, 1, 7]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LRL,boxR00LRL),(ruleR00LRRLLL,boxR00LRRLLL),(ruleR00LRRLLRL,boxR00LRRLLRL),(ruleR00LRRLLRRL,boxR00LRRLLRRL),(ruleR00LRRLLRRR,boxR00LRRLLRRR),(ruleR00LRRLR,boxR00LRRLR),(ruleR00LRRR,boxR00LRRR),(ruleR00R,boxR00R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((237,130,1,0),boxR00)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 237 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 237 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit
theorem geometryR00LRRLLL : EfficientHigh.check ruleR00LRRLLL boxR00LRRLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRLLL boxR00LRRLLL).symm.trans geometryR00LRRLLL) hit
theorem geometryR00LRRLLRL : EfficientHigh.check ruleR00LRRLLRL boxR00LRRLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00LRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRLLRL boxR00LRRLLRL).symm.trans geometryR00LRRLLRL) hit
theorem geometryR00LRRLLRRL : EfficientHigh.check ruleR00LRRLLRRL boxR00LRRLLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00LRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRLLRRL boxR00LRRLLRRL).symm.trans geometryR00LRRLLRRL) hit
theorem geometryR00LRRLLRRR : EfficientHigh.check ruleR00LRRLLRRR boxR00LRRLLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00LRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRLLRRR boxR00LRRLLRRR).symm.trans geometryR00LRRLLRRR) hit
theorem areaR00LRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRLLRR 0 hit with left | right
  · exact areaR00LRRLLRRL p w left
  · exact areaR00LRRLLRRR p w right
theorem areaR00LRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRLLR 8 hit with left | right
  · exact areaR00LRRLLRL p w left
  · exact areaR00LRRLLRR p w right
theorem areaR00LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRLL 2 hit with left | right
  · exact areaR00LRRLLL p w left
  · exact areaR00LRRLLR p w right
theorem geometryR00LRRLR : EfficientHigh.check ruleR00LRRLR boxR00LRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR00LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRLR boxR00LRRLR).symm.trans geometryR00LRRLR) hit
theorem areaR00LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRL 6 hit with left | right
  · exact areaR00LRRLL p w left
  · exact areaR00LRRLR p w right
theorem geometryR00LRRR : EfficientHigh.check ruleR00LRRR boxR00LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR00LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRR boxR00LRRR).symm.trans geometryR00LRRR) hit
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRR 5 hit with left | right
  · exact areaR00LRRL p w left
  · exact areaR00LRRR p w right
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (237,130,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
end FifthStrict.CloudMiddle.LateFirstP0237B000
