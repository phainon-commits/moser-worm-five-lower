import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0498B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,-516003710329661),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-5381801554707744),(0,10878787173485113),(-8610882487532389,-516003710329661),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,-516003710329661),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 12, 9, 6, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR01L : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-5381801554707744),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR01RL : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]
def boxR01RLL : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(219301370312881648,221069929750888758),(10878787173485113,21757574346970226),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR01RLR : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(10878787173485113,21757574346970226),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]
def boxR01RLRL : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(10878787173485113,16318180760227669),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]
def boxR01RLRLL : Box := [(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(10878787173485113,16318180760227669),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]
def ruleR01RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 12, 9, 6, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01RLRLR : Box := [(66026219018932111,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(10878787173485113,16318180760227669),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]
def ruleR01RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR01RLRR : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(16318180760227669,21757574346970226),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,3229080932824645)]
def ruleR01RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 3, 6, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,3) .done .done) .done)
def boxR01RR : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(3229080932824645,4305441243766194)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01RLL,boxR01RLL),(ruleR01RLRLL,boxR01RLRLL),(ruleR01RLRLR,boxR01RLRLR),(ruleR01RLRR,boxR01RLRR),(ruleR01RR,boxR01RR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((498,158,2,0),boxR00),((498,158,3,0),boxR01)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 498 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 498 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (498,158,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit
theorem geometryR01RLRLL : EfficientHigh.check ruleR01RLRLL boxR01RLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLL boxR01RLRLL).symm.trans geometryR01RLRLL) hit
theorem geometryR01RLRLR : EfficientHigh.check ruleR01RLRLR boxR01RLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLR boxR01RLRLR).symm.trans geometryR01RLRLR) hit
theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRL 0 hit with left | right
  · exact areaR01RLRLL p w left
  · exact areaR01RLRLR p w right
theorem geometryR01RLRR : EfficientHigh.check ruleR01RLRR boxR01RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRR boxR01RLRR).symm.trans geometryR01RLRR) hit
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 3 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (498,158,3,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
end FifthStrict.CloudMiddle.LateFirstP0498B000
