import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0926Block0000
import Cloud.Route.Crop.Target0926
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0926Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((926,445,0,0),[(0,2358079250676146),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(2660915450746868,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582)]),((926,445,1,0),[(0,2358079250676146),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(2899359794025894,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582)]),((926,445,2,0),[(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(1236115599803336,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]),((926,445,3,0),[(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(523417716180223,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777)]),((926,449,0,0),[(0,1179039625338073),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-5439393586742557,0),(8610882487532388,12784403570437706),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0926.rows batchQueries = true := by native_decide
theorem linksP926L405S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S1O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S1O0.localLedger at h
  simp at h
theorem linksP926L405S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S2O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S2O0.localLedger at h
  simp at h
theorem linksP926L405S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S3O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S3O0.localLedger at h
  simp at h
theorem linksP926L405S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S4O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S4O0.localLedger at h
  simp at h
theorem linksP926L405S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S5O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S5O0.localLedger at h
  simp at h
theorem linksP926L405S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S6O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S6O0.localLedger at h
  simp at h
theorem linksP926L405S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S7O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S7O0.localLedger at h
  simp at h
theorem linksP926L405S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S8O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S8O0.localLedger at h
  simp at h
theorem linksP926L405S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S9O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S9O0.localLedger at h
  simp at h
theorem linksP926L405S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S10O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S10O0.localLedger at h
  simp at h
theorem linksP926L405S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L405S11O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L405S11O0.localLedger at h
  simp at h
theorem linksP926L445S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L445S0O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L445S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP926L445S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L445S1O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L445S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP926L445S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L445S2O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L445S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP926L445S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L445S3O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L445S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP926L449S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L449S0O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L449S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0926Block0000
