import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0044
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0044
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,5265,13,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,15162518184743621),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,5303,0,0),[(9432317002704587,10611356628042660),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(10773815832218480,12834955575535014),(-5439393586742557,-5099431487571148),(0,1076360310941548)]),((783,5304,0,0),[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10225422953944710),(-19037877553598949,-16318180760227671),(11047477604007604,12916323731298582),(-5439393586742557,-4079545190056918),(807270233206161,1076360310941548)]),((783,5371,0,0),[(9432317002704587,10611356628042660),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,12420557396254474),(-21757574346970227,-16318180760227671),(9144414928187716,12916323731298582),(-4079545190056918,-3399620991714099),(0,2152720621883097)]),((783,5371,1,0),[(9432317002704587,14148475504056880),(424454265121706416,431528502873734856),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,15953001520554736),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((783,5371,2,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,16469066479839330),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((783,5371,3,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12874200302975891),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((783,5371,4,0),[(9432317002704587,14148475504056880),(424454265121706416,431528502873734856),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15980699739126975),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((783,5371,5,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,16520655393714844),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((783,5371,8,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17150822112006616),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((783,5371,11,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17196215513946749),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((783,5615,0,0),[(9432317002704587,11790396253380733),(438602740625763297,439487020344766852),(7074237752028440,10611356628042660),(-21077650148627408,-20397725950284588),(9687242798473936,10763603109415485),(-20397725950284588,-19037877553598949),(11889074994149524,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((783,5615,2,0),[(9432317002704587,11790396253380733),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,14992599172242783),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((783,5615,3,0),[(9432317002704587,11790396253380733),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15057958292338945),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((783,5615,4,0),[(9432317002704587,11790396253380733),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,14551087161477650),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((783,5626,0,0),[(11790396253380733,14148475504056880),(442139859501777517,445676978377791737),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(11099849063354370,12916323731298582),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L5265S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5265S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5265S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L5303S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5303S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5303S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L5304S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5304S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5304S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L5371S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5371S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5371S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L5371S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5371S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5371S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L5371S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5371S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5371S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L5371S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5371S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5371S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L5371S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5371S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5371S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L5371S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5371S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5371S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L5371S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5371S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5371S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L5371S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5371S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5371S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L5615S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5615S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5615S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L5615S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5615S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5615S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L5615S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5615S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5615S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L5615S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5615S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5615S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L5626S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5626S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5626S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0044
