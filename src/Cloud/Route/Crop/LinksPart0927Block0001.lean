import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0927Block0001
import Cloud.Route.Crop.Target0927
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0927Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((927,179,5,0),[(0,4716158501352293),(438602740625763297,452751216129820178),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(230828576165157,8610882487532388)]),((927,179,6,0),[(0,4716158501352293),(438602740625763297,452751216129820178),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(0,5439393586742556),(3515210830110151,8610882487532388)]),((927,179,12,0),[(0,4716158501352293),(424454265121706416,438602740625763297),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(0,5439393586742556),(3164386183745513,8610882487532388)]),((927,179,13,0),[(0,4716158501352293),(424454265121706416,438602740625763297),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(1212771821638809,8610882487532388)]),((927,179,14,0),[(0,4716158501352293),(424454265121706416,438602740625763297),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,5439393586742556),(4126791012595780,8610882487532388)]),((927,179,16,0),[(0,4716158501352293),(438602740625763297,452751216129820178),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(684472203462515,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0927.rows batchQueries = true := by native_decide
theorem linksP927L179S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S5O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP927L179S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S6O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP927L179S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S12O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP927L179S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S13O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP927L179S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S14O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP927L179S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S16O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0927Block0001
