import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0255
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0255
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34632,4,0),[(70742377520284405,71921417145622478),(344205880622133796,344426950551884685),(1768559438007110,3537118876014220),(-10538825074313705,-10198862975142295),(-8072702332061615,-7534522176590841),(-11898673470999344,-11558711371827934),(-9687242798473938,-8634943238757592),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,34632,6,0),[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7905393966192771,-7534522176590841),(-11898673470999344,-11558711371827934),(-9579785470212997,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-612674737339064)]),((768,34632,13,0),[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7905393966192771,-7534522176590841),(-11898673470999344,-11558711371827934),(-9579785470212997,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-602591718205337)]),((768,34632,15,0),[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8072702332061615,-7540081419970865),(-11898673470999344,-11558711371827934),(-10397406416514736,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,34633,0,0),[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(1768559438007110,3537118876014220),(-10198862975142295,-10028881925556590),(-8072702332061615,-7534522176590841),(-11728692421413639,-11558711371827934),(-9687242798473938,-8624970467742743),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,34634,2,0),[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-10141172494419625),(-7775087174862403,-7534522176590841),(-11898673470999344,-11558711371827934),(-9483711800658168,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-723501478697219)]),((768,34634,7,0),[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-10141172494419625),(-7775087174862403,-7534522176590841),(-11898673470999344,-11558711371827934),(-9483711800658168,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-715682509168163)]),((768,34636,3,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-11558711371827934,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-130678608515603)]),((768,34636,12,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-11558711371827934,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-110753242612235)]),((768,34638,26,0),[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2567631130657247)]),((768,34641,9,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-10878787173485114,-9518938776799475),(-8221362913169383,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-287433419161652)]),((768,34641,11,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-10878787173485114,-9518938776799475),(-8295263740462801,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-158394841486352)]),((768,34641,23,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-10878787173485114,-9518938776799475),(-8295263740462801,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-139646176093623)]),((768,34643,10,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8045375930674611,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-402168564420423)]),((768,34645,9,0),[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8634991517345598),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34632S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34632S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34632S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34632S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34632S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34632S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34632S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34632S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34632S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34632S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34632S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34632S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34633S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34633S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34633S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34634S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34634S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34634S0O0.localLedger at h
  simp at h
theorem linksP768L34634S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34634S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34634S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34634S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34634S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34634S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34636S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34636S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34636S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L34636S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34636S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34636S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L34638S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34638S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34638S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L34641S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34641S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34641S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L34641S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34641S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34641S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L34641S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34641S23O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34641S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L34643S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34643S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34643S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L34645S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34645S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34645S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0255
