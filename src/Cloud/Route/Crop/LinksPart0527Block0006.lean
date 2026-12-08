import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0006
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,560,2,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(13454503886769356,13992684042240130),(-9489303469955511,-5439393586742557),(0,4305441243766194)]),((527,560,3,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,13454503886769356),(-9495645258806789,-5439393586742557),(0,4305441243766194)]),((527,560,4,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(14530864197710904,15069044353181679),(-9512858376870569,-5439393586742557),(418328921035309,4305441243766194)]),((527,560,5,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(13992684042240130,14530864197710904),(-9543434575748683,-5439393586742557),(228461484201012,4305441243766194)]),((527,560,6,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(13454503886769356,13992684042240130),(-9575312134775122,-5439393586742557),(38090364784389,4305441243766194)]),((527,560,7,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,13454503886769356),(-9607549981771751,-5439393586742557),(0,4305441243766194)]),((527,585,7,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,14378242610658873),(-10878787173485114,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L560S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L560S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L560S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L560S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L560S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L560S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L560S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L560S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L560S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L560S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L560S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L560S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L560S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L560S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L560S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L560S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L560S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L560S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L560S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L560S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L560S8O0.localLedger at h
  simp at h
theorem linksP527L585S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L585S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L585S0O0.localLedger at h
  simp at h
theorem linksP527L585S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L585S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L585S1O0.localLedger at h
  simp at h
theorem linksP527L585S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L585S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L585S2O0.localLedger at h
  simp at h
theorem linksP527L585S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L585S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L585S3O0.localLedger at h
  simp at h
theorem linksP527L585S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L585S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L585S4O0.localLedger at h
  simp at h
theorem linksP527L585S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L585S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L585S6O0.localLedger at h
  simp at h
theorem linksP527L585S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L585S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L585S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L585S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L585S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L585S9O0.localLedger at h
  simp at h
theorem linksP527L585S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L585S16O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L585S16O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0006
