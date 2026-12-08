import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0334B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(2152720621883097,3776144348488416),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨27692965090839808,[0, 8, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨23907434163287552,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨20457194783800576,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done
def boxR01 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]
def boxR01L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]
def boxR01LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(4305441243766194,5381801554707742),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]
def boxR01LRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(5381801554707742,5919981710178516),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01LRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]
def boxR01LRRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def boxR01LRRLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,4843621399236968),(-5439393586742557,0),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def boxR01LRRLLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,4843621399236968),(-5439393586742557,0),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def boxR01LRRLLLL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,4843621399236968),(-5439393586742557,0),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def boxR01LRRLLLLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,4843621399236968),(-5439393586742557,0),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def ruleR01LRRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR01LRRLLLLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,4843621399236968),(-5439393586742557,0),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def ruleR01LRRLLLLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01LRRLLLR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,4843621399236968),(-5439393586742557,0),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def ruleR01LRRLLLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01LRRLLR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,4843621399236968),(-5439393586742557,0),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def ruleR01LRRLLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01LRRLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4843621399236968,5381801554707742),(-5439393586742557,0),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]
def ruleR01LRRLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01LRRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(5919981710178516,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR01LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(-5439393586742557,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01LL,boxR01LL),(ruleR01LRL,boxR01LRL),(ruleR01LRRLLLLL,boxR01LRRLLLLL),(ruleR01LRRLLLLR,boxR01LRRLLLLR),(ruleR01LRRLLLR,boxR01LRRLLLR),(ruleR01LRRLLR,boxR01LRRLLR),(ruleR01LRRLR,boxR01LRRLR),(ruleR01LRRR,boxR01LRRR),(ruleR01R,boxR01R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((334,1804,1,0),boxR00),((334,1853,1,0),boxR01)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 334 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 334 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (334,1804,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit
theorem geometryR01LRRLLLLL : EfficientHigh.check ruleR01LRRLLLLL boxR01LRRLLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LRRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRLLLLL boxR01LRRLLLLL).symm.trans geometryR01LRRLLLLL) hit
theorem geometryR01LRRLLLLR : EfficientHigh.check ruleR01LRRLLLLR boxR01LRRLLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LRRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRLLLLR boxR01LRRLLLLR).symm.trans geometryR01LRRLLLLR) hit
theorem areaR01LRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRRLLLL 0 hit with left | right
  · exact areaR01LRRLLLLL p w left
  · exact areaR01LRRLLLLR p w right
theorem geometryR01LRRLLLR : EfficientHigh.check ruleR01LRRLLLR boxR01LRRLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRLLLR boxR01LRRLLLR).symm.trans geometryR01LRRLLLR) hit
theorem areaR01LRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRRLLL 1 hit with left | right
  · exact areaR01LRRLLLL p w left
  · exact areaR01LRRLLLR p w right
theorem geometryR01LRRLLR : EfficientHigh.check ruleR01LRRLLR boxR01LRRLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRLLR boxR01LRRLLR).symm.trans geometryR01LRRLLR) hit
theorem areaR01LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRRLL 1 hit with left | right
  · exact areaR01LRRLLL p w left
  · exact areaR01LRRLLR p w right
theorem geometryR01LRRLR : EfficientHigh.check ruleR01LRRLR boxR01LRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRLR boxR01LRRLR).symm.trans geometryR01LRRLR) hit
theorem areaR01LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRRL 4 hit with left | right
  · exact areaR01LRRLL p w left
  · exact areaR01LRRLR p w right
theorem geometryR01LRRR : EfficientHigh.check ruleR01LRRR boxR01LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRR boxR01LRRR).symm.trans geometryR01LRRR) hit
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRR 8 hit with left | right
  · exact areaR01LRRL p w left
  · exact areaR01LRRR p w right
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (334,1853,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
end FifthStrict.CloudMiddle.LateFirstP0334B002
