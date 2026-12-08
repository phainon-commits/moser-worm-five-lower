import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0027
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0027
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,2346,4,0),[(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(11511893841613632,12916323731298582),(-5439393586742557,-2719696793371279),(78176004347688,2152720621883097)]),((783,2346,10,0),[(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11647000389282867),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((783,2348,5,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8317514404925773)]),((783,2348,6,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8299964057321895)]),((783,2348,7,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,7157356876725637)]),((783,2471,0,0),[(4716158501352293,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(11368858796872405,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,2471,1,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,11885511746124349),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,2493,1,0),[(4716158501352293,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(9212554030261861,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,2793,0,0),[(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(8842797190035550,10611356628042660),(-20397725950284588,-19037877553598949),(4545569573017887,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8839014578456656,-8159090380113836),(0,2152720621883097)]),((783,2912,0,0),[(9432317002704587,10611356628042660),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(10077686151192509,10763603109415485),(-20749884202570883,-19037877553598949),(12916323731298582,13737982064594268),(-8839014578456656,-8159090380113836),(2152720621883097,3229080932824645)]),((783,2912,1,0),[(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8731393048953299,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14163165824550406),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]),((783,2989,1,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(14148475504056880,17685594380071100),(-10878787173485114,-5439393586742557),(2955172003487972,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(0,2152720621883097)]),((783,3029,0,0),[(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(0,3537118876014220),(-21757574346970227,-16318180760227671),(3935133665125580,7224490054787013),(-27196967933712784,-21757574346970227),(8610882487532388,9966244758557212),(-7479166181771017,-6799241983428197),(4305441243766194,5381801554707742)]),((783,3029,3,0),[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-21757574346970227,-16318180760227671),(8610882487532388,12843676706141425),(-32636361520455340,-21757574346970227),(8934390099997248,15827792083426611),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L2346S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2346S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2346S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L2346S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2346S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2346S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L2348S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2348S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2348S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L2348S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2348S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2348S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L2348S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2348S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2348S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L2471S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2471S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2471S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L2471S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2471S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2471S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L2493S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2493S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2493S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L2793S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2793S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2793S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L2912S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2912S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2912S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L2912S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2912S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2912S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L2989S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2989S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2989S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L3029S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3029S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3029S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L3029S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3029S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3029S1O0.localLedger at h
  simp at h
theorem linksP783L3029S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3029S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3029S2O0.localLedger at h
  simp at h
theorem linksP783L3029S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3029S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3029S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0027
