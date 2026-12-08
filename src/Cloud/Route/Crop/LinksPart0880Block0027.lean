import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0027
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0027
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,12858,5,0),[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-3849782886139536,-2152720621883098)]),((880,12960,0,0),[(64847179393594037,66026219018932111),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-11664892289882485,-10763603109415486),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(5439393586742556,5779355685913965),(-3767261088295421,-3229080932824647)]),((880,12987,1,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6541676617139249),(5439393586742556,8159090380113834),(-11620659735782303,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((880,12987,2,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-5637051170068294),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((880,13024,0,0),[(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-8610882487532389,-6583307892094662),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]),((880,13049,0,0),[(65436699206263074,66026219018932111),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-10763603109415486,-8907499647054174),(5439393586742556,5779355685913965),(-3767261088295421,-3229080932824647)]),((880,13075,0,0),[(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-10636897036059193,-9687242798473938),(10878787173485113,12238635570170752),(-10763603109415486,-9225911346468672),(5439393586742556,6119317785085375),(-3767261088295421,-3229080932824647)]),((880,13174,0,0),[(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-8610882487532389,-6703561928480799),(5439393586742556,5779355685913965),(-2152720621883098,-1076360310941549)]),((880,13201,2,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-11361807961295795,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((880,13250,0,0),[(64847179393594037,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12768142333191167,-10763603109415486),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,5779355685913965),(-4305441243766195,-2152720621883098)]),((880,13250,2,0),[(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12086316084581724,-10763603109415486),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((880,13286,0,0),[(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-11226960100389157,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-9076713936285321),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((880,13286,1,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-9654904791421595),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((880,13376,0,0),[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-12404387672152362,-8610882487532389),(2719696793371278,5439393586742556),(-16170392796583701,-12916323731298583),(5439393586742556,6119317785085375),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L12858S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12858S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12858S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L12960S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12960S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12960S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L12960S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12960S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12960S1O0.localLedger at h
  simp at h
theorem linksP880L12987S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12987S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12987S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L12987S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12987S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12987S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L13024S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13024S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13024S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L13049S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13049S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13049S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L13075S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13075S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13075S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L13174S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13174S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13174S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L13201S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13201S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13201S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L13201S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13201S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13201S3O0.localLedger at h
  simp at h
theorem linksP880L13250S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13250S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13250S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L13250S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13250S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13250S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L13286S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13286S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13286S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L13286S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13286S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13286S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L13376S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13376S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13376S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0027
