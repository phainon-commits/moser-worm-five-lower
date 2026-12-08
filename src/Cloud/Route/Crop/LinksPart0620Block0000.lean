import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0620Block0000
import Cloud.Route.Crop.Target0620
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0620Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((620,105,0,0),[(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(4365301648861322,8595276974391595),(-5439393586742557,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0620.rows batchQueries = true := by native_decide
theorem linksP620L105S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P620L105S0O0.localLedger k = some b → Target0620.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P620L105S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0620Block0000
