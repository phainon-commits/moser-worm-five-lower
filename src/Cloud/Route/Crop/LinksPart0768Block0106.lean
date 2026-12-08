import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0106
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0106
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27499,3,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-485074429240761)]),((768,27499,4,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-233392385361027)]),((768,27499,5,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4286369760352176,-2152720621883098)]),((768,27499,7,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4290295458075363,-2152720621883098)]),((768,27499,8,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-805113189128636)]),((768,27499,9,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-776650439483654)]),((768,27499,10,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-192427643150465)]),((768,27499,11,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-150930395319963)]),((768,27500,1,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4234605746523150,-2152720621883098)]),((768,27500,2,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8782440089721648),(-1359848396685640,0),(-3316997682734382,-2152720621883098)]),((768,27500,3,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8913555367257121),(-2719696793371279,-1359848396685640),(-2152720621883098,-1383195957873853)]),((768,27500,4,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-76816998124133)]),((768,27501,0,0),[(73100456770960552,75458536021636699),(345311230270888240,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8745427526400083,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8680337361273666),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27501,1,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8982931698220898),(-4079545190056918,-2719696793371279),(-2152720621883098,-320883995465939)]),((768,27501,2,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8865093752962853),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27501,3,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8865093752962853),(-1359848396685640,0),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27499S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27499S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27499S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27499S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27499S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27499S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27499S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27499S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27499S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27499S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27499S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27499S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27499S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27499S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27499S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27499S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27499S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27499S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27499S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27499S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27499S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27499S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27499S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27499S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27500S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27500S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27500S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27500S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27500S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27500S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27500S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27500S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27500S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27500S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27500S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27500S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27501S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27501S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27501S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27501S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27501S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27501S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27501S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27501S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27501S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27501S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27501S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27501S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0106
