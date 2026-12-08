import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0008
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,620,13,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(4630867029384343,8610882487532388),(-5439393586742557,-673721210432057),(12916323731298582,13154291773881019),(-10495726121275727,-5439393586742557),(0,4305441243766194)]),((527,620,20,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,13879767630654877),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,624,2,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,21222713256085320),(-5439393586742557,0),(4617120602169728,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(12989822477217,4305441243766194)]),((527,628,0,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12281553973899668),(-10878787173485114,-5439393586742557),(14530864197710904,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]),((527,628,1,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,11798404923571600),(-10622778791659342,-5439393586742557),(13992684042240130,14530864197710904),(-5439393586742557,0),(0,4305441243766194)]),((527,628,2,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,11284369826711055),(-9791035277502109,-5439393586742557),(13454503886769356,13992684042240130),(-5439393586742557,0),(0,4305441243766194)]),((527,628,3,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,10753436503472675),(-8927997870830144,-5439393586742557),(12916323731298582,13454503886769356),(-5439393586742557,0),(172320692110122,4305441243766194)]),((527,628,7,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12471535261732546),(-10878787173485114,-5439393586742557),(12916323731298582,13454503886769356),(-5439393586742557,0),(0,4305441243766194)]),((527,628,9,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-772951723181687),(8610882487532388,11512702327818739),(-9825069520318103,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]),((527,628,10,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,-772961811244852),(8610882487532388,11512695842635275),(-9825063755710580,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]),((527,640,0,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(15607224508652453,16145404664123228),(-9511361740642401,-5439393586742557),(402082095307578,4305441243766194)]),((527,640,1,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(15607224508652453,16145404664123228),(-9665389891930055,-5439393586742557),(525796337359415,4305441243766194)]),((527,640,2,0),[(0,9432317002704587),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,15607224508652453),(-9519439396934053,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L620S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L620S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L620S9O0.localLedger at h
  simp at h
theorem linksP527L620S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L620S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L620S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L620S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L620S20O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L620S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L624S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L624S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L624S0O0.localLedger at h
  simp at h
theorem linksP527L624S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L624S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L624S1O0.localLedger at h
  simp at h
theorem linksP527L624S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L624S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L624S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L628S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L628S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L628S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L628S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L628S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L628S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L628S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L628S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L628S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L628S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L628S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L628S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L628S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L628S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L628S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L628S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L628S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L628S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L628S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L628S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L628S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L640S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L640S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L640S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L640S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L640S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L640S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L640S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L640S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L640S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0008
