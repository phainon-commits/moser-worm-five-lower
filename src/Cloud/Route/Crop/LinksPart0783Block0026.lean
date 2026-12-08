import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0026
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0026
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,2308,0,0),[(4716158501352293,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,13185413809033969),(-5439393586742557,-2719696793371279),(487404051256007,2152720621883097)]),((783,2310,1,0),[(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(11087442907388860,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,2310,3,0),[(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(11411612008566988,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]),((783,2315,0,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(9687242798473936,9956332876209323),(-10198862975142295,-9518938776799475),(11151730531061678,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,2315,7,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(11435269957841521,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,2322,7,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10792751847355708,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,2322,8,0),[(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-15844029541667118,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(11935914592001998,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,2324,3,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10765378608532579,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,2324,5,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(11081950677571289,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]),((783,2324,10,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(11087909840598226,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,2325,0,0),[(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-15881440403339730,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,13185413809033969),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,2329,10,0),[(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10911938710774142,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]),((783,2330,8,0),[(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10921657839057978,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]),((783,2330,12,0),[(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(11024162648880692,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((783,2334,4,0),[(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-9518938776799475,-8839014578456656),(10858406403587425,12916323731298582),(-2719696793371279,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L2308S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2308S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2308S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L2310S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2310S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2310S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L2310S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2310S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2310S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L2312S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2312S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2312S12O0.localLedger at h
  simp at h
theorem linksP783L2315S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2315S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2315S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L2315S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2315S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2315S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L2322S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2322S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2322S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L2322S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2322S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2322S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L2324S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2324S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2324S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L2324S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2324S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2324S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L2324S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2324S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2324S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L2325S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2325S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2325S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L2329S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2329S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2329S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L2330S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2330S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2330S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L2330S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2330S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2330S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L2334S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2334S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2334S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0026
