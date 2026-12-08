import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0992Block0002
import Cloud.Route.Crop.Target0992
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0992Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((992,2086,1,0),[(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(198078657056796327,212227132560853208),(21757574346970226,23117422743655865),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-8610882487532389,-4914059138560923),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]),((992,2097,0,0),[(73100456770960552,74279496396298625),(346637649849393573,353711887601422013),(208690013684838987,212227132560853208),(23117422743655865,24477271140341504),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-8610882487532389,-4669442341776608),(-2719696793371279,0),(-12625800482504584,-8610882487532389)]),((992,2097,1,0),[(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(198078657056796327,212227132560853208),(23117422743655865,24477271140341504),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-8610882487532389,-5116630329224108),(-5439393586742557,0),(-12916323731298583,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0992.rows batchQueries = true := by native_decide
theorem linksP992L1944S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S0O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S0O0.localLedger at h
  simp at h
theorem linksP992L1944S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S1O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S1O0.localLedger at h
  simp at h
theorem linksP992L1944S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S2O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S2O0.localLedger at h
  simp at h
theorem linksP992L1944S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S3O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S3O0.localLedger at h
  simp at h
theorem linksP992L1944S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S4O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S4O0.localLedger at h
  simp at h
theorem linksP992L1944S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S5O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S5O0.localLedger at h
  simp at h
theorem linksP992L1944S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S6O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S6O0.localLedger at h
  simp at h
theorem linksP992L1944S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S8O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S8O0.localLedger at h
  simp at h
theorem linksP992L1944S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S9O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S9O0.localLedger at h
  simp at h
theorem linksP992L2086S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L2086S1O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L2086S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP992L2097S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L2097S0O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L2097S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP992L2097S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L2097S1O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L2097S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0992Block0002
