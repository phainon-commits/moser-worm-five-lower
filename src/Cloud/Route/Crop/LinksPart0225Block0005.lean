import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0225Block0005
import Cloud.Route.Crop.Target0225
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0225Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((225,482,0,0),[(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(196310097618789216,198078657056796327),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-2220447554519345),(-21757574346970227,-16318180760227671),(-8610882487532389,-144254979808289)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0225.rows batchQueries = true := by native_decide
theorem linksP225L474S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L474S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L474S1O0.localLedger at h
  simp at h
theorem linksP225L474S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L474S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L474S2O0.localLedger at h
  simp at h
theorem linksP225L474S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L474S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L474S3O0.localLedger at h
  simp at h
theorem linksP225L474S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L474S8O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L474S8O0.localLedger at h
  simp at h
theorem linksP225L474S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L474S9O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L474S9O0.localLedger at h
  simp at h
theorem linksP225L482S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L482S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L482S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP225L482S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L482S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L482S1O0.localLedger at h
  simp at h
theorem linksP225L482S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L482S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L482S2O0.localLedger at h
  simp at h
theorem linksP225L482S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L482S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L482S3O0.localLedger at h
  simp at h
theorem linksP225L674S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L674S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L674S1O0.localLedger at h
  simp at h
theorem linksP225L674S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L674S4O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L674S4O0.localLedger at h
  simp at h
theorem linksP225L674S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L674S5O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L674S5O0.localLedger at h
  simp at h
theorem linksP225L674S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L674S7O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L674S7O0.localLedger at h
  simp at h
theorem linksP225L1031S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1031S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1031S2O0.localLedger at h
  simp at h
theorem linksP225L1031S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1031S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1031S3O0.localLedger at h
  simp at h
theorem linksP225L1031S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1031S4O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1031S4O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0225Block0005
