import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0002
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,352,3,0),[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,16215483556628875),(-10509893364839524,-5439393586742557),(4305441243766194,8610882487532388)]),((527,352,4,0),[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,16106295404959143),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,352,5,0),[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11759505352006165),(-21757574346970227,-16318180760227671),(11289260375618408,12916323731298582),(-5439393586742557,0),(4305441243766194,6920788192619418)]),((527,352,6,0),[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,16325327432404352),(-5439393586742557,0),(0,4305441243766194)]),((527,352,7,0),[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,16325327432404352),(-5439393586742557,0),(4305441243766194,7546823128469055)]),((527,352,8,0),[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11516839874868397),(-16318180760227671,-10878787173485114),(11550944734126547,12916323731298582),(-5439393586742557,-597887077890601),(4305441243766194,6620378641923416)]),((527,352,9,0),[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,16106046806259712),(-5439393586742557,0),(4305441243766194,7546823128469055)]),((527,352,10,0),[(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(9592501473832869,12916323731298582),(-5439393586742557,0),(4305441243766194,7546823128469055)]),((527,353,0,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(0,14148475504056880),(-22437498545313047,-21757574346970227),(11839963420357033,12378143575827807),(-21476790402586395,-16318180760227671),(12916323731298582,16658337279794994),(-10802368653856010,-5439393586742557),(0,4305441243766194)]),((527,353,1,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(0,14148475504056880),(-22437498545313047,-21757574346970227),(11839963420357033,12378143575827807),(-21511881009730985,-16318180760227671),(13234304526300733,16064732584718066),(-10802368653856010,-5439393586742557),(0,4305441243766194)]),((527,353,7,0),[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(9887988770280140,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,353,8,0),[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(9888759786536346,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]),((527,366,2,0),[(9432317002704587,11790396253380733),(311266461089251372,318340698841279812),(0,14148475504056880),(-23117422743655867,-21757574346970227),(12916323731298582,13215093971730222),(-20722224895099425,-16318180760227671),(14454190594198907,16657155535252772),(-10101564596704798,-5439393586742557),(4305441243766194,8610882487532388)]),((527,366,3,0),[(9432317002704587,11790396253380733),(311266461089251372,318340698841279812),(0,14148475504056880),(-23117422743655867,-21757574346970227),(12916323731298582,13215059384085084),(-20722220571643782,-16318180760227671),(14454301562893726,16657070507291807),(-5439393586742557,-263892203189461),(4305441243766194,7072975272379402)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L352S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L352S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L352S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L352S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L352S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L352S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L352S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L352S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L352S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L352S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L352S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L352S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L352S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L352S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L352S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L352S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L352S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L352S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L352S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L352S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L352S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L352S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L352S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L352S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L353S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L353S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L353S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L353S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L353S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L353S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L353S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L353S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L353S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L353S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L353S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L353S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L366S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L366S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L366S0O0.localLedger at h
  simp at h
theorem linksP527L366S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L366S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L366S1O0.localLedger at h
  simp at h
theorem linksP527L366S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L366S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L366S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L366S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L366S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L366S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0002
