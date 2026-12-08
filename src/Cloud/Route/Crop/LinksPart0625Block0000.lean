import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0000
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,91,0,0),[(56593902016227524,66026219018932111),(318340698841279812,325414936593308252),(0,7074237752028440),(5987647393859833,10878787173485113),(-13454503886769358,-12916323731298583),(5439393586742556,9550793097251836),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-5381801554707744,-4305441243766195)]),((625,91,2,0),[(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(0,7074237752028440),(5698803087006918,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]),((625,250,0,0),[(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-16764119989570493,-12916323731298583),(0,2719696793371278),(-5919981710178518,-5381801554707744)]),((625,308,3,0),[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-11072239475622798,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]),((625,308,4,0),[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-11119410538407847,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]),((625,308,5,0),[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-11072239475622798,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]),((625,308,6,0),[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-11119410538407847,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]),((625,308,7,0),[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-10891704217792353,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]),((625,308,8,0),[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-11510016020713005,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]),((625,308,9,0),[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-10891704217792353,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]),((625,308,10,0),[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-11510016020713005,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]),((625,1331,0,0),[(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(0,7074237752028440),(19037877553598947,21757574346970226),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-12916323731298583,-9997058747495650),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195)]),((625,1331,1,0),[(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(0,7074237752028440),(19037877553598947,21757574346970226),(-7534522176590841,-6458161865649292),(16318180760227669,21757574346970226),(-12916323731298583,-10183667739927553),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]),((625,1415,1,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-12906311328607013,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]),((625,1415,2,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-12361241025994332,-8610882487532389),(0,4773494948719257),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L91S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L91S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L91S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L91S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L91S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L91S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L250S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L250S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L250S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L308S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L308S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L308S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L308S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L308S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L308S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L308S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L308S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L308S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L308S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L308S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L308S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L308S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L308S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L308S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L308S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L308S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L308S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L308S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L308S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L308S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L308S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L308S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L308S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L1331S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1331S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1331S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L1331S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1331S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1331S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L1415S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1415S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1415S0O0.localLedger at h
  simp at h
theorem linksP625L1415S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1415S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1415S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L1415S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1415S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1415S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0000
