import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0911Block0002
import Cloud.Route.Crop.Target0911
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0911Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((911,2535,5,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15774507654363385),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((911,2671,0,0),[(4716158501352293,7074237752028440),(431528502873734856,438602740625763297),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(5105547150685134,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,14105003096370811),(-5439393586742557,0),(6458161865649291,8610882487532388)]),((911,2671,4,0),[(4716158501352293,9432317002704587),(438602740625763297,452751216129820178),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17017003954118780),(-5439393586742557,0),(6458161865649291,8610882487532388)]),((911,2672,1,0),[(4716158501352293,7074237752028440),(431528502873734856,438602740625763297),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,11649936736239913),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((911,2672,9,0),[(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17132186577036527),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((911,2672,10,0),[(4716158501352293,9432317002704587),(445676978377791737,452751216129820178),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,16593645413019623),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((911,2784,0,0),[(4716158501352293,5895198126690366),(431528502873734856,438602740625763297),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,12455333111713118),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((911,2784,1,0),[(4716158501352293,5895198126690366),(431528502873734856,438602740625763297),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,12455333111713118),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((911,2784,2,0),[(4716158501352293,9432317002704587),(424454265121706416,431528502873734856),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17062869333299862),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((911,2878,0,0),[(4716158501352293,9432317002704587),(431528502873734856,438602740625763297),(224607048626902978,226375608064910089),(-10878787173485114,-9518938776799475),(10763603109415485,11301783264886259),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,7971129226929811)]),((911,3063,2,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(215764251436867428,219301370312881648),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,11179830831008650),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((911,3063,3,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(215764251436867428,219301370312881648),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12291835151417000),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((911,3063,5,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(215764251436867428,219301370312881648),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11348713655307222),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0911.rows batchQueries = true := by native_decide
theorem linksP911L2535S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2535S5O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2535S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP911L2671S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2671S0O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2671S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP911L2671S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2671S4O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2671S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP911L2672S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2672S1O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2672S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP911L2672S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2672S9O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2672S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP911L2672S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2672S10O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2672S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP911L2784S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2784S0O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2784S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP911L2784S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2784S1O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2784S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP911L2784S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2784S2O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2784S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP911L2878S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2878S0O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2878S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP911L3063S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L3063S0O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L3063S0O0.localLedger at h
  simp at h
theorem linksP911L3063S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L3063S1O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L3063S1O0.localLedger at h
  simp at h
theorem linksP911L3063S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L3063S2O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L3063S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP911L3063S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L3063S3O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L3063S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP911L3063S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L3063S4O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L3063S4O0.localLedger at h
  simp at h
theorem linksP911L3063S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L3063S5O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L3063S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0911Block0002
