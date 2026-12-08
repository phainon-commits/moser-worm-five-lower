import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0031
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0031
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,3601,4,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21588414100934609,-20397725950284588),(10259550871632954,10763603109415485),(-16318180760227671,-15253287694801317),(13140778092695145,13720980795856959),(-6799241983428197,-5439393586742557),(1448047071932048,2152720621883097)]),((783,3601,6,0),[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9377073046665498),(-19037877553598949,-16318180760227671),(9417777660961582,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((783,3601,9,0),[(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10674616304234287),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((783,3601,11,0),[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,14797252475957841),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((783,3601,12,0),[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14854257238601246),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((783,3601,13,0),[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9881760111851502,10763603109415485),(-16318180760227671,-14153380403280054),(12916323731298582,14004109494350785),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((783,3605,1,0),[(9432317002704587,11790396253380733),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10225422953944710),(-19037877553598949,-17678029156913310),(11557708780478887,12916323731298582),(-6799241983428197,-5439393586742557),(807270233206161,1076360310941548)]),((783,3625,0,0),[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-16318180760227671,-14958332363542032),(10904637114770279,12916323731298582),(-6799241983428197,-5439393586742557),(807270233206161,1076360310941548)]),((783,3625,1,0),[(9432317002704587,11790396253380733),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(11324978604407068,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]),((783,3625,2,0),[(9432317002704587,11790396253380733),(442139859501777517,445676978377791737),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(11251299714503287,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]),((783,3686,0,0),[(11790396253380733,12969435878718806),(435065621749749076,438602740625763297),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(12916323731298582,14543586686514242),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((783,3686,1,0),[(11790396253380733,12969435878718806),(431528502873734856,435065621749749076),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(12916323731298582,14261214592757814),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((783,3686,2,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11330470113648700),(-16318180760227671,-13598483966856393),(11624658211675466,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((783,3686,4,0),[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(11450157056769757,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((783,3686,6,0),[(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(11057882000010740,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((783,3701,0,0),[(11790396253380733,14148475504056880),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(10763603109415485,11301783264886259),(-17678029156913310,-16318180760227671),(12916323731298582,13871959469764927),(-5779355685913967,-5439393586742557),(1614540466412322,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L3601S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3601S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3601S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L3601S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3601S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3601S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L3601S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3601S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3601S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L3601S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3601S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3601S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L3601S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3601S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3601S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L3601S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3601S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3601S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L3605S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3605S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3605S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L3625S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3625S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3625S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L3625S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3625S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3625S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L3625S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3625S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3625S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L3686S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3686S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3686S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L3686S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3686S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3686S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L3686S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3686S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3686S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L3686S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3686S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3686S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L3686S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3686S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3686S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L3701S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3701S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3701S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0031
