import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0011
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,656,10,0),[(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-13598483966856393,-13015454083992500),(10763603109415485,11118286439940856),(-12915853195209515,-12238635570170754),(16145404664123228,16446473541804678),(-5896569477299654,-5439393586742557),(2847995699843779,3685674598021917)]),((527,668,2,0),[(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12618811616458846),(-19037877553598949,-16318180760227671),(16145404664123228,16616523699126665),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((527,668,3,0),[(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8887706146547896,12916323731298582),(-19037877553598949,-16318180760227671),(16145404664123228,16616620976878616),(-5439393586742557,-2719696793371279),(4305441243766194,7164796823310053)]),((527,668,4,0),[(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12618811616458846),(-19037877553598949,-16318180760227671),(16145404664123228,16616523699126665),(-5439393586742557,-2719696793371279),(4305441243766194,7164702427861864)]),((527,682,0,0),[(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8264281136754313),(-21757574346970227,-16318180760227671),(8610882487532388,11534665482481499),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]),((527,682,1,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15212742327788056),(-10878787173485114,-8159090380113836),(0,4305441243766194)]),((527,682,3,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15279098004409763),(-10878787173485114,-8159090380113836),(0,4305441243766194)]),((527,682,4,0),[(0,9432317002704587),(311266461089251372,314803579965265592),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15279098004409763),(-10878787173485114,-8159090380113836),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L656S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L656S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L656S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L668S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L668S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L668S0O0.localLedger at h
  simp at h
theorem linksP527L668S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L668S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L668S1O0.localLedger at h
  simp at h
theorem linksP527L668S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L668S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L668S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L668S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L668S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L668S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L668S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L668S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L668S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L668S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L668S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L668S5O0.localLedger at h
  simp at h
theorem linksP527L668S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L668S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L668S6O0.localLedger at h
  simp at h
theorem linksP527L682S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L682S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L682S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L682S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L682S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L682S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L682S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L682S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L682S2O0.localLedger at h
  simp at h
theorem linksP527L682S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L682S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L682S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L682S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L682S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L682S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L815S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L815S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L815S0O0.localLedger at h
  simp at h
theorem linksP527L815S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L815S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L815S1O0.localLedger at h
  simp at h
theorem linksP527L829S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L829S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L829S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0011
