import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0892B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,-1076360310941549)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨805233225392128,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨51871538220214272,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨19380822592321536,[1, 8, 0, 9, 6, 3]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) .done .done))
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((892,241,1,0),boxR00)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 892 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 892 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (892,241,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
end FifthStrict.CloudMiddle.LateFirstP0892B000
