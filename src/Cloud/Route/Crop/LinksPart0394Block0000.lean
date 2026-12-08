import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0394Block0000
import Cloud.Route.Crop.Target0394
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0394Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((394,564,0,0),[(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,538180155470774),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,5924167535816181)]),((394,564,2,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,6823347590505689)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0394.rows batchQueries = true := by native_decide
theorem linksP394L564S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P394L564S0O0.localLedger k = some b → Target0394.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P394L564S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP394L564S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P394L564S1O0.localLedger k = some b → Target0394.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P394L564S1O0.localLedger at h
  simp at h
theorem linksP394L564S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P394L564S2O0.localLedger k = some b → Target0394.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P394L564S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0394Block0000
