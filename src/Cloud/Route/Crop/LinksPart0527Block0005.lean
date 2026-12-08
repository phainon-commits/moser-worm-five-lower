import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0005
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,555,2,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4565535291173916,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,555,5,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4528361498985689,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,555,13,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4528471026528627,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]),((527,555,14,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4528471026528627,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]),((527,555,15,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4528471026528627,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((527,560,0,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(14530864197710904,15069044353181679),(-9477466568982900,-5439393586742557),(218602564184742,4305441243766194)]),((527,560,1,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(13992684042240130,14530864197710904),(-9483290984308986,-5439393586742557),(17113678584007,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L555S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S1O0.localLedger at h
  simp at h
theorem linksP527L555S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L555S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S3O0.localLedger at h
  simp at h
theorem linksP527L555S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S4O0.localLedger at h
  simp at h
theorem linksP527L555S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L555S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S6O0.localLedger at h
  simp at h
theorem linksP527L555S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S9O0.localLedger at h
  simp at h
theorem linksP527L555S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S12O0.localLedger at h
  simp at h
theorem linksP527L555S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L555S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L555S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S15O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L555S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S16O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S16O0.localLedger at h
  simp at h
theorem linksP527L555S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S20O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S20O0.localLedger at h
  simp at h
theorem linksP527L555S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L555S26O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L555S26O0.localLedger at h
  simp at h
theorem linksP527L560S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L560S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L560S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L560S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L560S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L560S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0005
