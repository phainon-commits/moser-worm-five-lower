import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0025
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0025
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,2083,2,0),[(0,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,15725779426971176),(-17678029156913310,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8609269838577820)]),((783,2083,3,0),[(0,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,14155938447868401),(-17678029156913310,-16318180760227671),(12916323731298582,17023484814126551),(-2719696793371279,0),(4305441243766194,7092580702565242)]),((783,2110,0,0),[(4716158501352293,9432317002704587),(445676978377791737,449214097253805957),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13185413809033969),(-14958332363542032,-13598483966856393),(12916323731298582,14795754398577792),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,2110,1,0),[(4716158501352293,9432317002704587),(445676978377791737,449214097253805957),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13185413809033969),(-16318180760227671,-14958332363542032),(12916323731298582,14976152026403626),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,2110,2,0),[(4716158501352293,9432317002704587),(445676978377791737,449214097253805957),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13826376556352475),(-13598483966856393,-12009077549532468),(12916323731298582,13998185639544927),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,2235,0,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,13185413809033969),(-5439393586742557,-2719696793371279),(161883870189668,2152720621883097)]),((783,2235,3,0),[(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(86855341549556,2152720621883097)]),((783,2243,3,0),[(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11891310941292522),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8180970308255482)]),((783,2243,5,0),[(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(15069044353181679,16713789921862822),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,2243,7,0),[(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(15069044353181679,16713789921862822),(-2719696793371279,0),(0,4305441243766194)]),((783,2243,9,0),[(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(15069044353181679,16713789921862822),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,2243,10,0),[(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(15069044353181679,16713789921862822),(-2719696793371279,0),(0,4305441243766194)]),((783,2289,0,0),[(0,4716158501352293),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-9518938776799475),(12916323731298582,13454503886769356),(-5439393586742557,-2719696793371279),(11021929584041,2152720621883097)]),((783,2296,0,0),[(0,589519812669036),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-10878787173485114,-10538825074313705),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3931549520398135)]),((783,2296,3,0),[(0,1179039625338073),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10769289894736958,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((783,2296,4,0),[(0,1179039625338073),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(11336922150618855,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4290108108330864)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L2083S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2083S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2083S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L2083S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2083S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2083S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L2110S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2110S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2110S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L2110S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2110S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2110S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L2110S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2110S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2110S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L2235S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2235S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2235S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L2235S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2235S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2235S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L2243S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2243S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2243S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L2243S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2243S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2243S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L2243S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2243S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2243S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L2243S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2243S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2243S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L2243S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2243S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2243S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L2289S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2289S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2289S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L2296S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2296S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2296S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L2296S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2296S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2296S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L2296S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2296S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2296S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0025
