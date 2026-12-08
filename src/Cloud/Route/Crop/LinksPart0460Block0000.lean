import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0460Block0000
import Cloud.Route.Crop.Target0460
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0460Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((460,75,0,0),[(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(194541538180782106,198078657056796327),(0,21757574346970226),(0,6920433669256751),(-21757574346970227,-10878787173485114),(0,8698830222207561),(-10878787173485114,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0460.rows batchQueries = true := by native_decide
theorem linksP460L75S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P460L75S0O0.localLedger k = some b → Target0460.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P460L75S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP460L75S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P460L75S1O0.localLedger k = some b → Target0460.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P460L75S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0460Block0000
