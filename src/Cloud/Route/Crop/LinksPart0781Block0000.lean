import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0781Block0000
import Cloud.Route.Crop.Target0781
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0781Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((781,37,0,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(8660130250177610,12212279964719425),(-8159090380113836,-5439393586742557),(-2126679727973731,0)]),((781,37,1,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8610882487532388,11758568603283672),(-8159090380113836,-5439393586742557),(-2241183568355641,0)]),((781,37,2,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,11301213289317420),(-8159090380113836,-5439393586742557),(-2354332725969637,0)]),((781,37,3,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,10842968064064800),(-8159090380113836,-5439393586742557),(-2468389809268512,0)]),((781,37,4,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(8850510016505517,11581438787347459),(-10878787173485114,-8159090380113836),(-2138582921932856,0)]),((781,37,5,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8610882487532388,11096226728102084),(-10878787173485114,-8159090380113836),(-2296368156173647,0)]),((781,37,6,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,10610698336018884),(-10878787173485114,-8159090380113836),(-2457836254045717,0)]),((781,37,7,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,10106566834882911),(-10878787173485114,-8159090380113836),(-2583480919041831,0)]),((781,37,8,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-23091099564121856,-21757574346970227),(8015504455066187,8610882487532388),(-16318180760227671,-15753532409314883),(10378747102538614,10676470346128883),(-8514914022064855,-5439393586742557),(-831345756238144,0)]),((781,37,9,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12279150132562563),(-5439393586742557,0),(-3688267950831342,0)]),((781,37,10,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-22603021774361593,-21757574346970227),(8139798040174090,8610882487532388),(-16318180760227671,-16220062096154044),(10424430896582720,10476247512455395),(-5439393586742557,0),(-543756692673370,0)]),((781,37,11,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,21222713256085320),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12035922606191299),(-10878787173485114,-5439393586742557),(-3232637695666358,0)]),((781,37,13,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,21222713256085320),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,11613114585110591),(-5439393586742557,0),(-2987193677702487,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0781.rows batchQueries = true := by native_decide
theorem linksP781L37S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S0O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP781L37S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S1O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP781L37S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S2O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP781L37S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S3O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP781L37S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S4O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP781L37S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S5O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP781L37S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S6O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP781L37S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S7O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP781L37S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S8O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP781L37S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S9O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP781L37S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S10O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP781L37S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S11O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP781L37S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S12O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S12O0.localLedger at h
  simp at h
theorem linksP781L37S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S13O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP781L37S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L37S14O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L37S14O0.localLedger at h
  simp at h
theorem linksP781L131S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L131S0O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L131S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0781Block0000
