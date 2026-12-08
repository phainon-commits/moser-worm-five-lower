import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0994Block0000
import Cloud.Route.Crop.Target0994
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0994Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((994,70,0,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(0,10878787173485113),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1883155324315029),(-5439393586742557,0),(0,1076360310941548)]),((994,70,1,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1536289522166834),(-10878787173485114,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0994.rows batchQueries = true := by native_decide
theorem linksP994L70S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P994L70S0O0.localLedger k = some b → Target0994.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P994L70S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP994L70S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P994L70S1O0.localLedger k = some b → Target0994.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P994L70S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0994Block0000
