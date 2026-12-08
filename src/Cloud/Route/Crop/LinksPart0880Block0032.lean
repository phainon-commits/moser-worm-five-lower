import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0032
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0032
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,17091,1,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11610676156128348,-8610882487532389),(366615347522110,5439393586742556),(-11700807956478809,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((880,17091,2,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11610676156128348,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((880,17091,3,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-10930964077327977,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-6438566523526617),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((880,17091,4,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-10356710449129936,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-7082994880830375),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((880,17218,0,0),[(68384298269608258,70742377520284405),(350174768725407793,353711887601422013),(10611356628042660,11053496487544437),(14958332363542030,16318180760227669),(-11301783264886261,-10763603109415486),(9518938776799473,10878787173485113),(-10763603109415486,-8858382308654161),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]),((880,17253,0,0),[(67205258644270184,68384298269608258),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-8610882487532389,-6627728516515283),(5439393586742556,5779355685913965),(-2152720621883098,-1076360310941549)]),((880,17253,1,0),[(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-8610882487532389,-7180548613366743),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]),((880,17291,1,0),[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4844738291944556),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((880,17452,1,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8685312938141985),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((880,17476,0,0),[(67205258644270184,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(-11124769461676448,-10763603109415486),(8159090380113834,10878787173485113),(-10763603109415486,-8780070836029681),(5439393586742556,6119317785085375),(-2152720621883098,-1141999735078518)]),((880,17476,2,0),[(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-11193835224409921,-10763603109415486),(8159090380113834,10878787173485113),(-11565906052376643,-9601970562265393),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]),((880,17651,1,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-11947407057675108,-8610882487532389),(5439393586742556,8159090380113834),(-12056640605629084,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]),((880,17651,2,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-11947407057675108,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]),((880,17651,3,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9784475154140896,-8610882487532389),(8159090380113834,10878787173485113),(-8610882487532389,-6981208485220219),(6799241983428195,8159090380113834),(-2152720621883098,0)]),((880,17869,2,0),[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6291833483059363),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]),((880,17932,0,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,12379916066049770),(20397725950284586,21077650148627406),(-8196982946802590,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6514189527317541),(5439393586742556,6799241983428195),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L17091S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17091S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17091S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L17091S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17091S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17091S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L17091S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17091S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17091S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L17091S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17091S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17091S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L17218S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17218S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17218S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L17253S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17253S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17253S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L17253S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17253S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17253S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L17291S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17291S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17291S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L17452S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17452S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17452S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L17476S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17476S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17476S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L17476S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17476S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17476S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L17651S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17651S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17651S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L17651S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17651S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17651S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L17651S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17651S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17651S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L17869S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17869S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17869S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L17932S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L17932S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L17932S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0032
