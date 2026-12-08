import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0004
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,6974,0,0),[(65436699206263074,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-11594112276986849,-10763603109415486),(2719696793371278,4079545190056917),(-10763603109415486,-8748590314346391),(4079545190056917,4419507289228326),(-4305441243766195,-2152720621883098)]),((880,7069,0,0),[(70742377520284405,73100456770960552),(342879461043628464,343100530973379353),(7074237752028440,8842797190035550),(9518938776799473,10198862975142293),(-8745427526400083,-8610882487532389),(3399620991714097,4079545190056917),(-11624896722311733,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((880,7069,1,0),[(70742377520284405,73100456770960552),(342879461043628464,343100530973379353),(7074237752028440,8842797190035550),(9518938776799473,10198862975142293),(-8745427526400083,-8610882487532389),(2719696793371278,3399620991714097),(-11624604889055879,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((880,7071,1,0),[(70742377520284405,73100456770960552),(342879461043628464,343100530973379353),(7074237752028440,8842797190035550),(10198862975142293,10878787173485113),(-8745427526400083,-8610882487532389),(3399620991714097,4079545190056917),(-10763603109415486,-9729123392704720),(1359848396685639,2039772595028458),(-3229080932824647,-2690900777353873)]),((880,7306,7,0),[(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12684889150767566,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,7306,8,0),[(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12547112869239227,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,7306,9,0),[(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12680621179472700,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,7307,0,0),[(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8879972565267777,-8610882487532389),(8159090380113834,9518938776799473),(-11998410863887034,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,7472,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-8610882487532389,-4336334496058075),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((880,7938,0,0),[(65436699206263074,66026219018932111),(339563412097365133,341331971535372243),(7074237752028440,7295307681779328),(10878787173485113,11558711371827932),(-6770432096323937,-6458161865649292),(4759469388399736,5439393586742556),(-7534522176590841,-6762273014951021),(1019886297514229,1359848396685639),(-3030792845551076,-2152720621883098)]),((880,7938,1,0),[(65436699206263074,66026219018932111),(339563412097365133,341331971535372243),(7074237752028440,7295307681779328),(10878787173485113,11558711371827932),(-6602819647408253,-6458161865649292),(4079545190056917,4759469388399736),(-7534522176590841,-6845177438619479),(1019886297514229,1359848396685639),(-2781151472734496,-2152720621883098)]),((880,7938,2,0),[(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(7074237752028440,7958517471031995),(10878787173485113,11558711371827932),(-6831830210475834,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6480341193094165),(1019886297514229,1359848396685639),(-3202569502826212,-2152720621883098)]),((880,9493,2,0),[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7800298685864393,-6458161865649292),(5439393586742556,6799241983428195),(-6458161865649292,-4815959930037688),(2719696793371278,5439393586742556),(-1076360310941549,0)]),((880,9525,1,0),[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-6458161865649292,-4382898833901324),(0,2719696793371278),(-1076360310941549,0)]),((880,9534,1,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4626076640532702),(2719696793371278,5439393586742556),(-1076360310941549,0)]),((880,9574,15,0),[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8480358802843967,-7534522176590841),(4079545190056917,5439393586742556),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L6974S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L6974S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L6974S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L7069S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L7069S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L7069S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L7069S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L7069S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L7069S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L7071S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L7071S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L7071S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L7306S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L7306S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L7306S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L7306S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L7306S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L7306S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L7306S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L7306S9O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L7306S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L7307S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L7307S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L7307S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L7472S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L7472S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L7472S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L7938S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L7938S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L7938S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L7938S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L7938S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L7938S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L7938S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L7938S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L7938S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L9493S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L9493S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L9493S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L9525S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L9525S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L9525S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L9534S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L9534S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L9534S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L9574S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L9574S15O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L9574S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0004
