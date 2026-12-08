import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0041
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0041
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2918,14,0),[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,16430664105672757),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((527,2924,2,0),[(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(15069044353181679,16222592758856657),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2924,5,0),[(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(15069044353181679,16222592038280717),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2924,9,0),[(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(15069044353181679,16222592038280717),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2924,11,0),[(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(15069044353181679,16220857611992224),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2924,15,0),[(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(15069044353181679,16222592038280717),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((527,2924,18,0),[(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(15069044353181679,16099722311231003),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2925,2,0),[(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(15069044353181679,16457794510403977),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((527,2925,4,0),[(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(15069044353181679,16457794510403977),(-2719696793371279,0),(0,4305441243766194)]),((527,2925,6,0),[(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(15069044353181679,16457794510403977),(-5439393586742557,-2719696793371279),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2918S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2918S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2918S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2918S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2918S15O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2918S15O0.localLedger at h
  simp at h
theorem linksP527L2919S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2919S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2919S12O0.localLedger at h
  simp at h
theorem linksP527L2924S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2924S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2924S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2924S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2924S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2924S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2924S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2924S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2924S6O0.localLedger at h
  simp at h
theorem linksP527L2924S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2924S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2924S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2924S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2924S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2924S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2924S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2924S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2924S13O0.localLedger at h
  simp at h
theorem linksP527L2924S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2924S15O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2924S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2924S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2924S16O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2924S16O0.localLedger at h
  simp at h
theorem linksP527L2924S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2924S17O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2924S17O0.localLedger at h
  simp at h
theorem linksP527L2924S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2924S18O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2924S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2925S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2925S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2925S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2925S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2925S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2925S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2925S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2925S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2925S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0041
