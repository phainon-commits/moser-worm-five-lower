import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0386Block0006
import Cloud.Route.Crop.Target0386
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0386Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((386,1978,2,0),[(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8354630551038769,-1154310054443957),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0386.rows batchQueries = true := by native_decide
theorem linksP386L1978S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1978S2O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1978S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0386Block0006
