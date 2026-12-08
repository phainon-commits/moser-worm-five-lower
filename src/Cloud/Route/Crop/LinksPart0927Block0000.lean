import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0927Block0000
import Cloud.Route.Crop.Target0927
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0927Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((927,179,1,0),[(0,4716158501352293),(424454265121706416,438602740625763297),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(0,5439393586742556),(3164386183745513,8610882487532388)]),((927,179,2,0),[(0,4716158501352293),(438602740625763297,452751216129820178),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(2192645573011691,8610882487532388)]),((927,179,3,0),[(0,4716158501352293),(438602740625763297,452751216129820178),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(2331611525417597,8610882487532388)]),((927,179,4,0),[(0,4716158501352293),(438602740625763297,452751216129820178),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(0,5439393586742556),(3290206669271079,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0927.rows batchQueries = true := by native_decide
theorem linksP927L146S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L146S0O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L146S0O0.localLedger at h
  simp at h
theorem linksP927L146S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L146S4O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L146S4O0.localLedger at h
  simp at h
theorem linksP927L146S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L146S5O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L146S5O0.localLedger at h
  simp at h
theorem linksP927L146S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L146S7O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L146S7O0.localLedger at h
  simp at h
theorem linksP927L146S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L146S8O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L146S8O0.localLedger at h
  simp at h
theorem linksP927L146S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L146S10O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L146S10O0.localLedger at h
  simp at h
theorem linksP927L146S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L146S11O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L146S11O0.localLedger at h
  simp at h
theorem linksP927L146S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L146S12O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L146S12O0.localLedger at h
  simp at h
theorem linksP927L146S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L146S13O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L146S13O0.localLedger at h
  simp at h
theorem linksP927L146S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L146S15O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L146S15O0.localLedger at h
  simp at h
theorem linksP927L146S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L146S16O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L146S16O0.localLedger at h
  simp at h
theorem linksP927L146S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L146S17O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L146S17O0.localLedger at h
  simp at h
theorem linksP927L179S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S1O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP927L179S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S2O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP927L179S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S3O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP927L179S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S4O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0927Block0000
