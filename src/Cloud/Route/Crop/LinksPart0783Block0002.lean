import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0002
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,247,3,0),[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,15016748554308654),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]),((783,247,4,0),[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,15154235164308961),(-10878787173485114,-5439393586742557),(4305441243766194,8354114618665458)]),((783,247,5,0),[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,15154157342107400),(-5439393586742557,0),(831886908769368,4305441243766194)]),((783,247,6,0),[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,15154157342107400),(-5439393586742557,0),(0,4305441243766194)]),((783,247,7,0),[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,15154157342107400),(-5439393586742557,0),(4305441243766194,8495545661363401)]),((783,268,0,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11301783264886259),(-21757574346970227,-17211731675670935),(11751215846388041,12916323731298582),(-9023234951718193,-5439393586742557),(0,4305441243766194)]),((783,268,1,0),[(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-17350994505364277),(12916323731298582,14330005816058003),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((783,268,2,0),[(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(9676542245759304,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((783,268,3,0),[(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,15791151517434265),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((783,268,4,0),[(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,15701344696832915),(-10509893364839524,-5439393586742557),(4305441243766194,8610882487532388)]),((783,268,5,0),[(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(9676787241579033,12916323731298582),(-5439393586742557,0),(4305441243766194,7546823128469055)]),((783,268,6,0),[(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,15790905801038596),(-5439393586742557,0),(0,4305441243766194)]),((783,268,7,0),[(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,15790905801038596),(-5439393586742557,0),(4305441243766194,7546823128469055)]),((783,269,0,0),[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(0,14148475504056880),(-22437498545313047,-21757574346970227),(11839963420357033,12378143575827807),(-21757574346970227,-16318180760227671),(12916323731298582,14993827033645189),(-10802368653856010,-5439393586742557),(0,4305441243766194)]),((783,269,1,0),[(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,15658464663772825),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L247S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L247S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L247S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L247S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L247S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L247S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L247S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L247S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L247S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L247S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L247S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L247S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L247S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L247S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L247S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L247S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L247S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L247S8O0.localLedger at h
  simp at h
theorem linksP783L268S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L268S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L268S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L268S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L268S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L268S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L268S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L268S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L268S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L268S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L268S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L268S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L268S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L268S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L268S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L268S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L268S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L268S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L268S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L268S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L268S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L268S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L268S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L268S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L269S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L269S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L269S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L269S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L269S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L269S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0002
