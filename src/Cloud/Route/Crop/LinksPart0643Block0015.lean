import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0015
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,5006,2,0),[(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(-2152720621883098,-484380514610176),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]),((643,5049,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-3917847768891823,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((643,5106,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4273995309728043,0),(-2719696793371279,0),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L5006S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L5006S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L5006S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L5037S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L5037S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L5037S0O0.localLedger at h
  simp at h
theorem linksP643L5049S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L5049S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L5049S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L5106S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L5106S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L5106S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0015
