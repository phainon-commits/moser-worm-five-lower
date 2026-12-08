import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0237Block0000
import Cloud.Route.Crop.Target0237
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0237Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((237,130,0,0),[(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(1463691496173622,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]),((237,130,1,0),[(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,226375608064910089),(0,5439393586742556),(2026078679785498,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0237.rows batchQueries = true := by native_decide
theorem linksP237L130S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P237L130S0O0.localLedger k = some b → Target0237.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P237L130S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP237L130S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P237L130S1O0.localLedger k = some b → Target0237.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P237L130S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP237L130S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P237L130S2O0.localLedger k = some b → Target0237.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P237L130S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0237Block0000
