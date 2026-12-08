import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0007
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,1710,24,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-4305441243766195,-766659654070295),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]),((625,1710,25,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-4305441243766195,-766659654070295),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]),((625,1710,26,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,-766664698101878),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]),((625,1710,27,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,-766664698101878),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]),((625,1717,1,0),[(58362461454234633,58951981266903670),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,7759718010630053),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]),((625,1720,4,0),[(60131020892241743,61310060517579817),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,7873033621286278),(-10763603109415486,-10494513031680099),(0,2719696793371278),(-2152720621883098,0)]),((625,1720,5,0),[(60131020892241743,61310060517579817),(310382181370247816,310824321229749594),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,7821784098678682),(-10763603109415486,-10494513031680099),(0,2719696793371278),(-2152720621883098,0)]),((625,1723,3,0),[(58362461454234633,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13769033123017091,14958332363542030),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-625758234688531)]),((625,1726,1,0),[(60131020892241743,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,7645108245584908),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1726,8,0),[(60131020892241743,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(14286968697442909,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-401845025823193)]),((625,1726,9,0),[(60131020892241743,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(14286960050531624,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-10225422953944712),(2719696793371278,4813583470586318),(-3943778414682311,-2152720621883098)]),((625,1726,10,0),[(60131020892241743,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(14286929786342129,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,-3463808545403)]),((625,1728,0,0),[(59541501079572706,60131020892241743),(310382181370247816,311266461089251372),(5305678314021330,7074237752028440),(12918559768513571,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-585952899166039)]),((625,1728,7,0),[(58951981266903670,60131020892241743),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(14574113165652469,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-555481183799280)]),((625,1728,8,0),[(58951981266903670,60131020892241743),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(14574076416279510,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,-197006182675635)]),((625,1732,1,0),[(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8016689081912172),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L1710S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1710S24O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1710S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L1710S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1710S25O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1710S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L1710S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1710S26O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1710S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L1710S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1710S27O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1710S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L1717S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1717S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1717S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L1720S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1720S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1720S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L1720S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1720S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1720S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L1723S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1723S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1723S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L1726S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1726S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1726S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L1726S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1726S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1726S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L1726S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1726S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1726S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L1726S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1726S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1726S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L1728S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1728S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1728S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L1728S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1728S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1728S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L1728S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1728S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1728S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L1732S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1732S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1732S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0007
