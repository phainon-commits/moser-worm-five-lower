import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0013
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,2026,0,0),[(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17168086008156193),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4268333744564483,-2152720621883098)]),((625,2054,0,0),[(58951981266903670,61310060517579817),(309940041510746038,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16488161809813373),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10400615861753185,-8863321136149520),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,2054,1,0),[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-10370946867984009,-9482757037537164),(0,2719696793371278),(-2152720621883098,-100080792359278)]),((625,2054,2,0),[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10454654013250049,-8687010615057518),(0,2719696793371278),(-2152720621883098,0)]),((625,2054,3,0),[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10454654733825989,-8687009894481578),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,2054,4,0),[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10452454094904071,-8712623486858300),(0,2719696793371278),(-2152720621883098,0)]),((625,2054,5,0),[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10452454815480011,-8712622045706419),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,2054,6,0),[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10278006262617949,-8816003075872634),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,2054,7,0),[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10266822924023263,-8885656107997517),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,2060,0,0),[(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5650891632443131),(6799241983428195,8159090380113834),(-10433607431183451,-9211633854785997),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((625,2060,1,0),[(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10651453390630795,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2060,10,0),[(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8665009269869918),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,2060,11,0),[(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9377953590464640),(2719696793371278,5439393586742556),(-2152720621883098,-445540750847792)]),((625,2072,0,0),[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-6512777198474399,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]),((625,2072,1,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8331090055642518,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((625,2072,8,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L2026S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2026S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2026S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L2054S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2054S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2054S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L2054S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2054S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2054S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L2054S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2054S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2054S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L2054S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2054S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2054S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L2054S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2054S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2054S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L2054S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2054S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2054S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L2054S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2054S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2054S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L2054S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2054S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2054S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L2060S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2060S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2060S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L2060S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2060S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2060S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L2060S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2060S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2060S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L2060S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2060S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2060S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L2072S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2072S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2072S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L2072S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2072S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2072S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L2072S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2072S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2072S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0013
