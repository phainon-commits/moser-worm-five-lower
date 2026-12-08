import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0209Block0000
import Cloud.Route.Crop.Target0209
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0209Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((209,1106,0,0),[(63668139768255964,66026219018932111),(77816615272312842,84890853024341283),(224607048626902978,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-5635631635465747),(-5439393586742557,0),(-12916323731298583,-8986958997151678),(0,1359848396685639),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0209.rows batchQueries = true := by native_decide
theorem linksP209L55S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L55S0O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L55S0O0.localLedger at h
  simp at h
theorem linksP209L55S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L55S1O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L55S1O0.localLedger at h
  simp at h
theorem linksP209L55S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L55S2O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L55S2O0.localLedger at h
  simp at h
theorem linksP209L55S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L55S3O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L55S3O0.localLedger at h
  simp at h
theorem linksP209L607S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S0O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S0O0.localLedger at h
  simp at h
theorem linksP209L607S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S1O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S1O0.localLedger at h
  simp at h
theorem linksP209L607S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S2O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S2O0.localLedger at h
  simp at h
theorem linksP209L607S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S3O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S3O0.localLedger at h
  simp at h
theorem linksP209L607S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S4O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S4O0.localLedger at h
  simp at h
theorem linksP209L607S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S5O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S5O0.localLedger at h
  simp at h
theorem linksP209L607S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S6O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S6O0.localLedger at h
  simp at h
theorem linksP209L607S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S7O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S7O0.localLedger at h
  simp at h
theorem linksP209L607S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S8O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S8O0.localLedger at h
  simp at h
theorem linksP209L607S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S9O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S9O0.localLedger at h
  simp at h
theorem linksP209L1106S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L1106S0O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L1106S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP209L1106S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L1106S1O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L1106S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0209Block0000
