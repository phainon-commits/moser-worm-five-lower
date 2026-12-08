import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0003
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,269,2,0),[(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,15667164177101024),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((783,269,3,0),[(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(9975787345735654,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((783,269,4,0),[(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(9976548273928694,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]),((783,269,5,0),[(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17211711499544605),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((783,269,6,0),[(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17202923355375740),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]),((783,269,7,0),[(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(9975831300868017,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((783,269,8,0),[(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17211597648546026),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((783,438,2,0),[(0,9432317002704587),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11265361753979790),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,438,4,0),[(0,9432317002704587),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11250515007304215),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,438,6,0),[(0,9432317002704587),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11265361753979790),(-13598483966856393,-10878787173485114),(10913100999765974,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,438,8,0),[(0,9432317002704587),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11250515007304215),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,438,10,0),[(0,9432317002704587),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-14392126667878100),(10763603109415485,11120901410028492),(-15905485301894246,-13598483966856393),(12046901301218916,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,438,12,0),[(0,9432317002704587),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11135200518989378),(-13598483966856393,-10878787173485114),(10841595366898377,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,536,0,0),[(4716158501352293,9432317002704587),(438160600766261519,438602740625763297),(7074237752028440,7958517471031995),(-20397725950284588,-19037877553598949),(9687242798473936,10658181408186117),(-17678029156913310,-16318180760227671),(11735389116433550,12916323731298582),(-6969223033013902,-6799241983428197),(2152720621883097,3229080932824645)]),((783,536,1,0),[(4716158501352293,9432317002704587),(437718460906759741,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(8610882487532388,10747693513227852),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-7139204082599607,-6799241983428197),(2152720621883097,3229080932824645)]),((783,632,0,0),[(0,9432317002704587),(436834181187756186,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(6994523287446548,8610882487532388),(-13598483966856393,-11332479799946417),(12916323731298582,13454503886769356),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L269S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L269S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L269S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L269S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L269S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L269S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L269S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L269S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L269S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L269S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L269S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L269S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L269S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L269S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L269S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L269S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L269S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L269S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L269S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L269S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L269S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L438S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L438S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L438S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L438S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L438S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L438S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L438S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L438S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L438S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L438S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L438S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L438S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L438S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L438S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L438S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L438S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L438S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L438S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L536S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L536S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L536S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L536S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L536S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L536S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L632S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L632S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L632S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0003
