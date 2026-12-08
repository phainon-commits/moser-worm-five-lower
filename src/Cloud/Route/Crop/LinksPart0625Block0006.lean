import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0006
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,1649,7,0),[(66026219018932111,67205258644270184),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-12916323731298583,-10824677684970152),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,1655,1,0),[(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-12916323731298583,-10906665536042447),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,1661,3,0),[(66026219018932111,70742377520284405),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-12916323731298583,-11424346747161311),(0,2719696793371278),(-2152720621883098,0)]),((625,1661,10,0),[(66026219018932111,70742377520284405),(309497901651244261,310382181370247816),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11058111863735721),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1685,0,0),[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(360920635865292,2719696793371278),(-5779505430601577,-4305441243766195),(0,2355683085281908),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]),((625,1685,1,0),[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-6335699264005893,-4305441243766195),(0,2719696793371278),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]),((625,1685,2,0),[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-6823174652279998,-4305441243766195),(0,2719696793371278),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-4305441243766195,0)]),((625,1685,26,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8261040706750428,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]),((625,1697,1,0),[(66026219018932111,68384298269608258),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8100648428757344,-6458161865649292),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]),((625,1705,0,0),[(70742377520284405,71921417145622478),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8006814309225214,-4305441243766195),(0,2719696793371278),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((625,1705,1,0),[(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-8438568280605730,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]),((625,1705,2,0),[(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8438563236574148,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]),((625,1705,3,0),[(70742377520284405,75458536021636699),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7694314214825588,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]),((625,1710,4,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8136791076774888,-4305441243766195),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]),((625,1710,5,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8596555996685768,-4305441243766195),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L1649S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1649S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1649S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L1655S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1655S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1655S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L1661S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1661S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1661S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L1661S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1661S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1661S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L1685S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1685S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1685S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L1685S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1685S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1685S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L1685S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1685S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1685S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L1685S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1685S26O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1685S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L1697S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1697S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1697S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L1705S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1705S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1705S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L1705S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1705S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1705S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L1705S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1705S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1705S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L1705S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1705S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1705S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L1710S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1710S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1710S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L1710S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1710S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1710S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L1710S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1710S14O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1710S14O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0006
