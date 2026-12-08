import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0043
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0043
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,5182,0,0),[(9432317002704587,10611356628042660),(431528502873734856,438602740625763297),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9386392255302422,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,5182,7,0),[(9432317002704587,14148475504056880),(424454265121706416,431528502873734856),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17055290315558952),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,5254,0,0),[(9432317002704587,14148475504056880),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10763603109415485,12788068419670475),(-10878787173485114,-9518938776799475),(12916323731298582,13454503886769356),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,5265,0,0),[(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(792871324477532,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]),((783,5265,1,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1083581923016029,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,13639379894064648),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,5265,2,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,15145084570442084),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,5265,3,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15331387318099326),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,5265,4,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17130501149911980),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,5265,5,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,15162518184743621),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,5265,6,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,15211742888958750),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,5265,7,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,15162518184743621),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,5265,9,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1771925781006203,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12971057959153853),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,5265,11,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1024324639982999,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14992550173078837),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((783,5265,12,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,15162518184743621),(-10878787173485114,-5439393586742557),(8610882487532388,17018481134796558),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L5182S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5182S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5182S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L5182S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5182S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5182S1O0.localLedger at h
  simp at h
theorem linksP783L5182S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5182S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5182S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L5254S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5254S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5254S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L5265S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5265S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5265S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L5265S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5265S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5265S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L5265S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5265S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5265S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L5265S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5265S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5265S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L5265S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5265S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5265S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L5265S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5265S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5265S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L5265S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5265S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5265S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L5265S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5265S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5265S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L5265S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5265S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5265S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L5265S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5265S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5265S10O0.localLedger at h
  simp at h
theorem linksP783L5265S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5265S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5265S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L5265S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5265S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5265S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0043
