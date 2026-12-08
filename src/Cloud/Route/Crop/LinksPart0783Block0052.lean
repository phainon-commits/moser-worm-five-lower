import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0052
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0052
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,6706,2,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(262370346803380,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((783,6706,3,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(262490682985423,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((783,6706,6,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(8610882487532388,17078515198693317),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((783,6706,7,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-5439393586742557,-2073670558919728),(10251277939261460,12294367975847433),(-14603740366017105,-10878787173485114),(12583889624084303,16868284285783901),(-5439393586742557,0),(2155922140786202,4305441243766194)]),((783,6706,9,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-10878787173485114,-5439393586742557),(8610882487532388,15133234699102547),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((783,6706,12,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,7945558869109512),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((783,6706,14,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(262490682985423,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((783,6706,15,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(587948894520890,8610882487532388),(-5439393586742557,0),(8610882487532388,13873554824896927),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((783,6706,17,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,13899803244677123),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((783,6706,19,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-10878787173485114,-5439393586742557),(715266016274624,8610882487532388),(-5439393586742557,0),(8610882487532388,15871034566184712),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((783,6706,21,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,15897282985964908),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((783,6706,25,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-5439393586742557,0),(8610882487532388,14653852099214841),(-5439393586742557,0),(8610882487532388,17161593281163405),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((783,6706,28,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-5439393586742557,0),(8610882487532388,16308961711646458),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L6706S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L6706S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L6706S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S5O0.localLedger at h
  simp at h
theorem linksP783L6706S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L6706S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L6706S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S8O0.localLedger at h
  simp at h
theorem linksP783L6706S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L6706S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S10O0.localLedger at h
  simp at h
theorem linksP783L6706S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L6706S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L6706S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L6706S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S17O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L6706S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S19O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L6706S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S21O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L6706S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S25O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L6706S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S28O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0052
