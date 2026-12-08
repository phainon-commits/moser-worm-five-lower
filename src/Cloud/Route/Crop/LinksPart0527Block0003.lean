import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0003
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,405,1,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(339517368708206,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,423,0,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8336875559867824),(-21757574346970227,-16318180760227671),(12378143575827807,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,423,1,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,7815167770394120),(-21757574346970227,-16318180760227671),(11839963420357033,12378143575827807),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,423,2,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,7293787122397348),(-21757574346970227,-16318180760227671),(11301783264886259,11839963420357033),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,435,0,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10691254402697645),(-21757574346970227,-16318180760227671),(12378143575827807,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,435,1,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16894866332224491),(8610882487532388,10229340725332554),(-21179916718029834,-16318180760227671),(11839963420357033,12378143575827807),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,435,5,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12492902500092613),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,435,6,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12103640891916263),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]),((527,435,7,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12103640891916263),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]),((527,435,8,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12103640891916263),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8371410602962381)]),((527,435,12,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12492813869251946),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]),((527,435,13,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12492810986948185),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]),((527,435,14,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12492813869251946),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((527,441,5,0),[(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10472469532799986),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L405S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L405S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L405S0O0.localLedger at h
  simp at h
theorem linksP527L405S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L405S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L405S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L423S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L423S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L423S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L423S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L423S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L423S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L423S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L423S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L423S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L435S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L435S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L435S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L435S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L435S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L435S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L435S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L435S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L435S4O0.localLedger at h
  simp at h
theorem linksP527L435S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L435S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L435S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L435S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L435S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L435S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L435S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L435S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L435S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L435S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L435S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L435S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L435S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L435S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L435S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L435S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L435S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L435S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L435S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L435S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L435S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L441S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L441S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L441S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0003
