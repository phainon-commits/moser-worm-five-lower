import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0243Block0000
import Cloud.Route.Crop.Target0243
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0243Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((243,103,0,0),[(56593902016227524,75458536021636699),(0,14148475504056880),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,-531173995602466),(0,10878787173485113),(2152720621883097,3229080932824645)]),((243,103,1,0),[(56593902016227524,75458536021636699),(0,14148475504056880),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,-531174716178406),(0,10878787173485113),(2152720621883097,3229080932824645)]),((243,103,2,0),[(56593902016227524,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,-591761461821437),(0,10878787173485113),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0243.rows batchQueries = true := by native_decide
theorem linksP243L103S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L103S0O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L103S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP243L103S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L103S1O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L103S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP243L103S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L103S2O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L103S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP243L192S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L192S0O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L192S0O0.localLedger at h
  simp at h
theorem linksP243L192S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L192S1O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L192S1O0.localLedger at h
  simp at h
theorem linksP243L192S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L192S2O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L192S2O0.localLedger at h
  simp at h
theorem linksP243L192S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L192S5O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L192S5O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0243Block0000
