import Cloud.Route.SnapshotBridge
import CropGlobal30
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Shard30Bindings
open FifthStrict.CropIntegerSnapshot.Block0030_000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact decoded source rows, including the four keys and their nine closed intervals. -/
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 30 = sourceRows := by native_decide
/-- Exact decoded target rows, including the four keys and their nine closed intervals. -/
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 30 = targetRows := by native_decide

theorem source_lookup (k : Endpoint.Key) (hk : k.1 = 30) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, hk, sourceRows_eq]
  rfl

theorem target_lookup (k : Endpoint.Key) (hk : k.1 = 30) : stationaryView.lookup k = target k := by
  rw [SnapshotBridge.lookup_decoded, hk, targetRows_eq]
  rfl

/-- One real historical source shard routes into the real historical target snapshot. -/
theorem historical_shard (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : ∃ k b, k.1 = 30 ∧ mixedView.lookup k = some b ∧ Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ stationaryView.has (nativeCoord p) := by
  obtain ⟨k,b,hk,found,inside⟩ := hit
  have localFound : source k = some b := by simpa [source_lookup k hk] using found
  rcases FifthStrict.CropShard30.shard p w ⟨k,b,localFound,inside⟩ with high | ⟨j,z,found,placed⟩
  · exact .inl high
  · have jp : j.1 = 30 := FifthStrict.CropShard30.target_part j z found
    exact .inr ⟨j,z,by simpa [target_lookup j jp] using found,placed⟩
#print axioms historical_shard
end FifthStrict.CloudRoute.Shard30Bindings
