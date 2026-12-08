import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0000
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,98,0,0),[(11790396253380733,14148475504056880),(442139859501777517,445676978377791737),(10169216768540882,10611356628042660),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-20397725950284588,-19037877553598949),(10763603109415485,12578953678892706),(-7479166181771017,-6799241983428197),(807270233206161,1076360310941548)]),((783,98,1,0),[(11790396253380733,14148475504056880),(438602740625763297,442139859501777517),(9727076909039105,10611356628042660),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(10763603109415485,12360854797290289),(-8159090380113836,-6799241983428197),(538180155470774,1076360310941548)]),((783,191,0,0),[(11790396253380733,14148475504056880),(438602740625763297,442139859501777517),(10611356628042660,14148475504056880),(-22097536446141637,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(10765673324092195,12916323731298582),(-6799241983428197,-6119317785085377),(0,2152720621883097)]),((783,191,2,0),[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,14611233635221109),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((783,191,3,0),[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14638902310179792),(-6799241983428197,-5439393586742557),(373879473577073,2152720621883097)]),((783,217,0,0),[(14148475504056880,18864634005409174),(436834181187756186,438602740625763297),(0,7074237752028440),(-22097536446141637,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(10698878096146857,12916323731298582),(-8159090380113836,-5439393586742557),(716944958215708,4305441243766194)]),((783,217,1,0),[(14148475504056880,18864634005409174),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9231865465464026,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((783,217,2,0),[(14148475504056880,18864634005409174),(436834181187756186,438602740625763297),(0,7074237752028440),(-23117422743655867,-21757574346970227),(9127337278400727,10763603109415485),(-21757574346970227,-17613173899543457),(12916323731298582,13379162628171121),(-9264694905307707,-5439393586742557),(1445111445550942,4305441243766194)]),((783,217,3,0),[(14148475504056880,18864634005409174),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8932976330002224,10763603109415485),(-21757574346970227,-17267424269526909),(12916323731298582,13822906262623608),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((783,217,4,0),[(14148475504056880,18864634005409174),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9231969948975381,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]),((783,217,5,0),[(14148475504056880,18864634005409174),(436834181187756186,438602740625763297),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9231969228399440,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((783,217,6,0),[(14148475504056880,18864634005409174),(436834181187756186,438602740625763297),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8933082254665460,10763603109415485),(-21757574346970227,-17267514341519457),(12916323731298582,13822826999270166),(-5439393586742557,0),(1454036499148480,4305441243766194)]),((783,217,7,0),[(14148475504056880,18864634005409174),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8933082254665460,10763603109415485),(-21757574346970227,-17267514341519457),(12916323731298582,13822826999270166),(-5439393586742557,0),(0,4197155253173818)]),((783,217,8,0),[(14148475504056880,18864634005409174),(436834181187756186,438602740625763297),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8933082254665460,10763603109415485),(-21757574346970227,-17267514341519457),(12916323731298582,13822826999270166),(-5439393586742557,0),(4305441243766194,7067356221196325)]),((783,219,0,0),[(14148475504056880,16506554754733027),(438602740625763297,442139859501777517),(0,7074237752028440),(-22097536446141637,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(10763603109415485,12471244869628573),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((783,219,1,0),[(14148475504056880,16506554754733027),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9674880597640790),(-21757574346970227,-19037877553598949),(9222931044379263,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L98S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L98S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L98S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L98S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L98S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L98S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L191S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L191S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L191S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L191S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L191S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L191S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L191S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L191S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L191S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L217S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L217S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L217S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L217S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L217S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L217S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L217S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L217S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L217S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L217S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L217S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L217S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L217S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L217S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L217S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L217S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L217S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L217S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L217S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L217S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L217S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L217S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L217S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L217S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L217S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L217S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L217S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L219S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L219S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L219S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L219S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L219S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L219S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0000
