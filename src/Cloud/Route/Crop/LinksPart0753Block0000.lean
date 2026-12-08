import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0753Block0000
import Cloud.Route.Crop.Target0753
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0753Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((753,190,7,0),[(70742377520284405,75458536021636699),(226375608064910089,229912726940924309),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8533414088758153,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((753,190,10,0),[(70742377520284405,75458536021636699),(226375608064910089,229912726940924309),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-6950008267577738,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0753.rows batchQueries = true := by native_decide
theorem linksP753L17S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S0O0.localLedger at h
  simp at h
theorem linksP753L17S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S1O0.localLedger at h
  simp at h
theorem linksP753L17S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S2O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S2O0.localLedger at h
  simp at h
theorem linksP753L17S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S3O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S3O0.localLedger at h
  simp at h
theorem linksP753L17S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S4O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S4O0.localLedger at h
  simp at h
theorem linksP753L17S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S5O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S5O0.localLedger at h
  simp at h
theorem linksP753L17S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S6O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S6O0.localLedger at h
  simp at h
theorem linksP753L17S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S7O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S7O0.localLedger at h
  simp at h
theorem linksP753L17S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S8O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S8O0.localLedger at h
  simp at h
theorem linksP753L17S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S9O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S9O0.localLedger at h
  simp at h
theorem linksP753L17S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S10O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S10O0.localLedger at h
  simp at h
theorem linksP753L17S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S11O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S11O0.localLedger at h
  simp at h
theorem linksP753L17S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S12O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S12O0.localLedger at h
  simp at h
theorem linksP753L17S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L17S13O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L17S13O0.localLedger at h
  simp at h
theorem linksP753L190S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L190S7O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L190S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP753L190S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L190S10O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L190S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0753Block0000
