import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0774Block0000
import Cloud.Route.Crop.Target0774
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0774Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((774,53,0,0),[(11790396253380733,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-16318180760227671,-10878787173485114),(0,3235005508206445),(-10878787173485114,-5439393586742557),(0,6784874599896959)]),((774,53,1,0),[(11790396253380733,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4599436227440941),(-10878787173485114,-5439393586742557),(0,6662150429187202)]),((774,53,2,0),[(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,6016213185864289),(-5439393586742557,0),(0,7641753244006502)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0774.rows batchQueries = true := by native_decide
theorem linksP774L53S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P774L53S0O0.localLedger k = some b → Target0774.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P774L53S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP774L53S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P774L53S1O0.localLedger k = some b → Target0774.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P774L53S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP774L53S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P774L53S2O0.localLedger k = some b → Target0774.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P774L53S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0774Block0000
