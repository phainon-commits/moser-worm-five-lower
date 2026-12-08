import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0005
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,1624,1,0),[(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-11294864294706738,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,1644,0,0),[(68384298269608258,68973818082277294),(309940041510746038,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7803612254326228),(9518938776799473,10878787173485113),(-12916323731298583,-11792883150140473),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,1644,1,0),[(68384298269608258,69563337894946331),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11449205175952516),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((625,1644,2,0),[(68384298269608258,69563337894946331),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11665400295920451),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1644,3,0),[(68384298269608258,69563337894946331),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11449205175952516),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,1644,4,0),[(68384298269608258,69563337894946331),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11449179955794602),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((625,1648,0,0),[(69563337894946331,70742377520284405),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7803612254326228),(9518938776799473,10878787173485113),(-12916323731298583,-11962029705233224),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1648,1,0),[(69563337894946331,70742377520284405),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7803612254326228),(9518938776799473,10878787173485113),(-12916323731298583,-11791207090503150),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((625,1648,2,0),[(69563337894946331,70742377520284405),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11518082868365550),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1648,3,0),[(69563337894946331,70742377520284405),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11518085750669311),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1649,0,0),[(66026219018932111,66615738831601147),(309940041510746038,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-7265432098855454),(8159090380113834,9518938776799473),(-11839963420357035,-11239387153056937),(1359848396685639,2719696793371278),(-3570419917510132,-2152720621883098)]),((625,1649,2,0),[(66026219018932111,67205258644270184),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-12916323731298583,-10824677684970152),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,1649,3,0),[(66026219018932111,67205258644270184),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-12916323731298583,-10938282246578468),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((625,1649,4,0),[(66026219018932111,67205258644270184),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-12916323731298583,-10938282967154409),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((625,1649,5,0),[(66026219018932111,67205258644270184),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-12916323731298583,-10824677684970152),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((625,1649,6,0),[(66026219018932111,67205258644270184),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-12916323731298583,-10938282246578468),(2719696793371278,4079545190056917),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L1624S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1624S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1624S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L1644S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1644S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1644S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L1644S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1644S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1644S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L1644S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1644S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1644S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L1644S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1644S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1644S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L1644S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1644S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1644S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L1648S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1648S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1648S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L1648S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1648S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1648S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L1648S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1648S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1648S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L1648S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1648S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1648S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L1649S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1649S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1649S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L1649S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1649S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1649S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L1649S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1649S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1649S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L1649S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1649S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1649S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L1649S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1649S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1649S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L1649S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1649S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1649S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0005
