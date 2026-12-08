import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0031
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0031
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,15758,0,0),[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-12458456808414662,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,7479166181771014),(-2152720621883098,0)]),((880,15758,1,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-12581301315306462,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]),((880,15980,0,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(8842797190035550,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-8610882487532389,-7122323195080336),(5439393586742556,5779355685913965),(-2152720621883098,-1076360310941549)]),((880,15980,1,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(8842797190035550,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-8610882487532389,-6707072574462326),(5439393586742556,5779355685913965),(-2152720621883098,-1076360310941549)]),((880,16373,0,0),[(70152857707615368,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-8003135048473637,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-7130660979286465),(6799241983428195,7139204082599604),(-2152720621883098,-1076360310941549)]),((880,16436,0,0),[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12723780075421717,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195)]),((880,16436,1,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12817332449761158,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]),((880,16436,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12817332449761158,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]),((880,16436,3,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12455219981290478,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-9294257253837706),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]),((880,17041,0,0),[(69563337894946331,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-11496600337855023,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-1076360310941549,0)]),((880,17041,1,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-11675879631821388,-8610882487532389),(0,5439393586742556),(-12424566680786744,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((880,17041,2,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-11675879631821388,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((880,17041,3,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-10996707264400362,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-6438566523526617),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((880,17041,4,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-10422324653108992,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-7082994880830375),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((880,17045,0,0),[(67205258644270184,68384298269608258),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-10763603109415486,-9098881013939209),(5439393586742556,5779355685913965),(-3229080932824647,-2152720621883098)]),((880,17091,0,0),[(69563337894946331,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11429697744094569,-8610882487532389),(5439393586742556,10878787173485113),(-12912823893956161,-8610882487532389),(5439393586742556,6119317785085375),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L15758S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L15758S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L15758S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L15758S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L15758S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L15758S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L15980S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L15980S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L15980S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L15980S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L15980S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L15980S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L16373S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L16373S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L16373S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L16436S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L16436S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L16436S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L16436S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L16436S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L16436S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L16436S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L16436S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L16436S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L16436S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L16436S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L16436S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L17041S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17041S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17041S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L17041S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17041S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17041S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L17041S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17041S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17041S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L17041S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17041S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17041S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L17041S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17041S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17041S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L17045S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17045S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17045S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L17091S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17091S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17091S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0031
