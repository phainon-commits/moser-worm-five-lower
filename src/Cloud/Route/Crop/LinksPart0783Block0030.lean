import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0030
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0030
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,3284,3,0),[(11790396253380733,14148475504056880),(438602740625763297,442139859501777517),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-17678029156913310),(10763603109415485,12477799228382263),(-7479166181771017,-6799241983428197),(0,1076360310941548)]),((783,3284,4,0),[(11790396253380733,14148475504056880),(438602740625763297,442139859501777517),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(10763603109415485,12537715117824800),(-7479166181771017,-6799241983428197),(0,1076360310941548)]),((783,3284,5,0),[(11790396253380733,14148475504056880),(442139859501777517,445676978377791737),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-17678029156913310),(10763603109415485,12762498061850176),(-7479166181771017,-6799241983428197),(0,1076360310941548)]),((783,3284,6,0),[(11790396253380733,14148475504056880),(442139859501777517,445676978377791737),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(10763603109415485,12736061571749541),(-7479166181771017,-6799241983428197),(0,1076360310941548)]),((783,3379,0,0),[(11790396253380733,12379916066049769),(442139859501777517,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(7916775463171061,8610882487532388),(-20397725950284588,-19037877553598949),(10763603109415485,12002347370249326),(-7139204082599607,-6799241983428197),(2152720621883097,2690900777353871)]),((783,3379,1,0),[(11790396253380733,12969435878718806),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(10763603109415485,11668655137443145),(-7479166181771017,-6799241983428197),(2152720621883097,3229080932824645)]),((783,3481,1,0),[(11790396253380733,14148475504056880),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,14593377763418510),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]),((783,3520,1,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(15069044353181679,15680254880209894),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((783,3520,3,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10776020074020101,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,15664235035903382),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((783,3573,0,0),[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10225422953944710),(-21729271565184010,-19037877553598949),(11527209683226394,12916323731298582),(-6799241983428197,-5439393586742557),(807270233206161,1076360310941548)]),((783,3573,1,0),[(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10769337452749023,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]),((783,3574,0,0),[(11790396253380733,14148475504056880),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10225422953944710),(-21757574346970227,-19037877553598949),(11163682003608809,12817173202478335),(-6799241983428197,-5439393586742557),(807270233206161,1076360310941548)]),((783,3574,1,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10776739929384540,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]),((783,3574,4,0),[(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10665645854352506),(-21285289420095257,-19037877553598949),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(156769942740796,1076360310941548)]),((783,3601,2,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,14066471739110910),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((783,3601,3,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8696582745849517,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14183519933138299),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L3284S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3284S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3284S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L3284S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3284S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3284S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L3284S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3284S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3284S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L3284S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3284S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3284S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L3379S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3379S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3379S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L3379S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3379S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3379S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L3481S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3481S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3481S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L3520S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3520S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3520S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L3520S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3520S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3520S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L3573S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3573S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3573S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L3573S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3573S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3573S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L3574S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3574S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3574S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L3574S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3574S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3574S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L3574S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3574S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3574S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L3601S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3601S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3601S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L3601S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3601S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3601S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0030
