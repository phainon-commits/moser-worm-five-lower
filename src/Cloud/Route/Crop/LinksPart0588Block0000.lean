import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0588Block0000
import Cloud.Route.Crop.Target0588
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0588Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((588,86,0,0),[(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(-5439393586742557,0),(4305441243766194,8215086696728679),(-5439393586742557,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0588.rows batchQueries = true := by native_decide
theorem linksP588L86S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P588L86S0O0.localLedger k = some b → Target0588.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P588L86S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0588Block0000
