import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0105
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0105
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27495,1,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3801508621589767,-2188510187689855)]),((768,27495,2,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4221352193251754,-2152720621883098)]),((768,27495,3,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-3395867601712655,-2152720621883098)]),((768,27495,5,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-887460607595180)]),((768,27495,6,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-2152720621883098,-907938655244818)]),((768,27495,7,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-502421574429452)]),((768,27497,0,0),[(73100456770960552,74279496396298625),(345532300200639129,345753370130390018),(3537118876014220,5305678314021330),(-11898673470999344,-11558711371827934),(-8879972565267777,-8610882487532389),(-13488774478493796,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1493780585716040)]),((768,27497,4,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-13438718229643468,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,-100516740803207),(-2914470271495649,-2152720621883098)]),((768,27498,2,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-11898673470999344,-11558711371827934),(-9041360318922493,-8610882487532389),(-12017063692679692,-10878787173485114),(-9687242798473938,-9221984207593605),(-5439393586742557,-4079545190056918),(-2152720621883098,-1576457307387337)]),((768,27498,3,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8857400163647424),(-4079545190056918,-2719696793371279),(-2152720621883098,-1267947041969591)]),((768,27498,6,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8644507443214247),(-1359848396685640,0),(-3485583629745518,-2152720621883098)]),((768,27498,7,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8734820108125743),(-2719696793371279,-1359848396685640),(-2152720621883098,-1204461419318415)]),((768,27498,9,0),[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-21857950575465)]),((768,27499,2,0),[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-833558644951048)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27495S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27495S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27495S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27495S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27495S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27495S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27495S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27495S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27495S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27495S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27495S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27495S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27495S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27495S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27495S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27495S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27495S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27495S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27497S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27497S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27497S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27497S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27497S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27497S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27498S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27498S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27498S1O0.localLedger at h
  simp at h
theorem linksP768L27498S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27498S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27498S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27498S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27498S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27498S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27498S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27498S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27498S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27498S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27498S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27498S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27498S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27498S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27498S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27499S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27499S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27499S1O0.localLedger at h
  simp at h
theorem linksP768L27499S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27499S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27499S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0105
