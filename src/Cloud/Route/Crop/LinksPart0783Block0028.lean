import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0028
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0028
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,3067,0,0),[(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,1026019434594772),(-16318180760227671,-13658207822810817),(2909524958816825,3384065288385183),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,3067,1,0),[(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,6606575289209510),(-21757574346970227,-16318180760227671),(601546883091787,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,3067,2,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,3067,5,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13516374698738143),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,3067,6,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13516374698738143),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,3067,7,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16922025559993328),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,3067,13,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,4710123177066661),(-10878787173485114,-5439393586742557),(0,6469557774146390),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,3067,14,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(1369009979335606,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,13163043889252866),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,3067,15,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-15922748860273852,-10878787173485114),(4578997090892081,8492022045014946),(-5439393586742557,-355306628713797),(8610882487532388,10465842395876318),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,3067,16,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(822926546950752,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14953493515958399),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,3067,17,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(3481123985250509,8610882487532388),(-5439393586742557,0),(8610882487532388,14650659227223021),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,3067,22,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13516374698738143),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L3029S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3029S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3029S4O0.localLedger at h
  simp at h
theorem linksP783L3029S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3029S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3029S5O0.localLedger at h
  simp at h
theorem linksP783L3029S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3029S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3029S6O0.localLedger at h
  simp at h
theorem linksP783L3067S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3067S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3067S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L3067S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3067S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3067S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L3067S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3067S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3067S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L3067S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3067S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3067S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L3067S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3067S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3067S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L3067S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3067S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3067S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L3067S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3067S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3067S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L3067S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3067S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3067S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L3067S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3067S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3067S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L3067S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3067S16O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3067S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L3067S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3067S17O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3067S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L3067S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3067S18O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3067S18O0.localLedger at h
  simp at h
theorem linksP783L3067S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3067S22O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3067S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0028
