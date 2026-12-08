import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0001
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,328,7,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8994405428919557,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,328,8,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14520926734917135),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,328,9,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,15377641808288212),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,328,10,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14260022039576486),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]),((527,328,11,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,15156894810104901),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]),((527,328,13,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9606884890178780,12916323731298582),(-5439393586742557,0),(4305441243766194,8397161825343716)]),((527,328,14,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8994471721906072,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((527,328,15,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,15377569030118234),(-5439393586742557,0),(0,4305441243766194)]),((527,328,16,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14520854677323097),(-5439393586742557,0),(4305441243766194,8194725382381382)]),((527,328,17,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,15377569030118234),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((527,328,18,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(9247617255520717,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((527,352,1,0),[(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11301783264886259),(-21467367431014055,-16318180760227671),(11703670084113995,12916323731298582),(-9141978660933294,-5439393586742557),(0,4305441243766194)]),((527,352,2,0),[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,16325572428224081),(-10878787173485114,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L328S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L328S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L328S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L328S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L328S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L328S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S12O0.localLedger at h
  simp at h
theorem linksP527L328S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L328S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L328S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S15O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L328S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S16O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L328S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S17O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L328S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S18O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L328S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S19O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S19O0.localLedger at h
  simp at h
theorem linksP527L352S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L352S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L352S0O0.localLedger at h
  simp at h
theorem linksP527L352S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L352S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L352S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L352S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L352S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L352S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0001
