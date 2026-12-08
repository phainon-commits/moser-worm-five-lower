import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0007
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,598,0,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-21234065117645575,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(14530864197710904,15069044353181679),(-9320785257082770,-5439393586742557),(0,4305441243766194)]),((527,598,1,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-20983652007996848,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(13992684042240130,14530864197710904),(-9324814717741371,-5439393586742557),(0,4305441243766194)]),((527,598,2,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-20720102798955008,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-9271051826253733,-5439393586742557),(0,4305441243766194)]),((527,598,8,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-18937346761564904,-16318180760227671),(8610882487532388,10563100692277130),(-10878787173485114,-7423046196310403),(12916323731298582,13347616534077257),(-5439393586742557,-2820579947040168),(4305441243766194,5821310364358621)]),((527,600,0,0),[(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12007261698162713),(-8159090380113836,-6799241983428197),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,600,6,0),[(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8116429762427591)]),((527,615,1,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5863661494678472),(8610882487532388,11413601518738376),(-15763541209126753,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(98530833511522,4305441243766194)]),((527,615,2,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-5863675185621339),(8610882487532388,11413595754130853),(-15763534003367349,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]),((527,620,0,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(5406324195110730,8610882487532388),(-10878787173485114,-5439393586742557),(14530864197710904,15069044353181679),(-10878787173485114,-5439393586742557),(100380551950475,4305441243766194)]),((527,620,1,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4743113305345045,8610882487532388),(-10878787173485114,-5439393586742557),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,620,5,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4916737519331313,8610882487532388),(-10878787173485114,-5439393586742557),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,620,6,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,8610882487532388),(-10878787173485114,-5439393586742557),(13454503886769356,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L598S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L598S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L598S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L598S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L598S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L598S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L598S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L598S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L598S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L598S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L598S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L598S3O0.localLedger at h
  simp at h
theorem linksP527L598S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L598S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L598S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L600S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L600S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L600S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L600S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L600S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L600S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L608S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L608S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L608S2O0.localLedger at h
  simp at h
theorem linksP527L615S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L615S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L615S0O0.localLedger at h
  simp at h
theorem linksP527L615S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L615S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L615S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L615S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L615S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L615S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L620S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L620S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L620S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L620S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L620S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L620S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L620S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L620S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L620S4O0.localLedger at h
  simp at h
theorem linksP527L620S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L620S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L620S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L620S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L620S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L620S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0007
