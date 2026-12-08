import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0451Block0000
import Cloud.Route.Crop.Target0451
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0451Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((451,103,0,0),[(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(221069929750888758,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-2072741736532579),(-5439393586742557,0),(2152720621883097,3229080932824645)]),((451,103,2,0),[(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-118892868434759),(-10878787173485114,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0451.rows batchQueries = true := by native_decide
theorem linksP451L28S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P451L28S0O0.localLedger k = some b → Target0451.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P451L28S0O0.localLedger at h
  simp at h
theorem linksP451L103S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P451L103S0O0.localLedger k = some b → Target0451.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P451L103S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP451L103S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P451L103S2O0.localLedger k = some b → Target0451.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P451L103S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0451Block0000
