import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0018
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0018
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,11650,3,0),[(68384298269608258,69563337894946331),(342658391113877575,343100530973379353),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-7803612254326228,-7669067215458535),(-5406263666731739,-4079545190056918),(-9590646711362333,-8610882487532389),(0,1327689272610498),(-3100190073217124,-2152720621883098)]),((784,11673,11,0),[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-190696099165734)]),((784,11704,1,0),[(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-8879972565267777,-8610882487532389),(0,2621744942627851),(-4003585497157851,-2152720621883098)]),((784,11705,1,0),[(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-8879972565267777,-8610882487532389),(0,2378549842173904),(-3831872250565469,-2152720621883098)]),((784,11757,1,0),[(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-199350216209689)]),((784,11772,0,0),[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,339962099171409),(-4239498457158325,-2152720621883098)]),((784,11781,0,0),[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-8341792409797002),(-9840530197694881,-8159090380113836),(-10494513031680099,-10225422953944712),(0,2719696793371278),(-2152720621883098,-502965609264438)]),((784,11826,2,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-951106918681060)]),((784,11827,6,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-799571960147119)]),((784,11827,7,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-911507667877517)]),((784,11832,3,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-3877329783764296,-2152720621883098)]),((784,11832,10,0),[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-685473804019643)]),((784,11840,1,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4168779693217622,-2152720621883098)]),((784,11904,3,0),[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-487638238436631)]),((784,11904,4,0),[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-572357072322963)]),((784,11923,21,0),[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-551860289698874)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L11650S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11650S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11650S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L11673S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11673S11O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11673S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L11704S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11704S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11704S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L11705S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11705S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11705S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L11757S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11757S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11757S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L11772S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11772S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11772S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L11781S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11781S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11781S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L11826S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11826S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11826S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L11827S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11827S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11827S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L11827S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11827S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11827S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L11832S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11832S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11832S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L11832S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11832S10O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11832S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L11840S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11840S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11840S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L11904S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11904S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11904S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L11904S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11904S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11904S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L11923S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11923S21O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11923S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0018
