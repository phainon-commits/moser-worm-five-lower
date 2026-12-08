import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0040
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0040
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2871,6,0),[(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10412783507082430),(-10878787173485114,-9518938776799475),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((527,2871,7,0),[(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9367622693207423),(-10878787173485114,-9518938776799475),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,3756255011382067)]),((527,2879,1,0),[(0,4716158501352293),(314803579965265592,318340698841279812),(0,3537118876014220),(-17678029156913310,-16318180760227671),(8739815140544452,10512630832837025),(-10878787173485114,-9518938776799475),(12916323731298582,13555727512570077),(-4079545190056918,-2719696793371279),(633300503056481,2152720621883097)]),((527,2887,0,0),[(4716158501352293,5895198126690366),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(247913431711550,2152720621883097)]),((527,2918,2,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,16430663385096816),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2918,4,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,16430664105672757),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2918,8,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,16430664105672757),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2918,10,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,16381284477630445),(-2719696793371279,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2871S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2871S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2871S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2871S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2871S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2871S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2879S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2879S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2879S0O0.localLedger at h
  simp at h
theorem linksP527L2879S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2879S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2879S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2879S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2879S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2879S6O0.localLedger at h
  simp at h
theorem linksP527L2879S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2879S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2879S7O0.localLedger at h
  simp at h
theorem linksP527L2879S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2879S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2879S8O0.localLedger at h
  simp at h
theorem linksP527L2879S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2879S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2879S9O0.localLedger at h
  simp at h
theorem linksP527L2887S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2887S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2887S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2918S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2918S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2918S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2918S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2918S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2918S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2918S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2918S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2918S5O0.localLedger at h
  simp at h
theorem linksP527L2918S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2918S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2918S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2918S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2918S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2918S9O0.localLedger at h
  simp at h
theorem linksP527L2918S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2918S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2918S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2918S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2918S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2918S12O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0040
