import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0003
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,155,6,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-11767482848242104,-8610882487532389),(16318180760227669,17678029156913308),(-14801993865645537,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,174,2,0),[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-13498515944631783,-12916323731298583),(5439393586742556,7725961910127046),(-4305441243766195,-2152720621883098)]),((113,209,3,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-11900979629260531,-8610882487532389),(5439393586742556,10722164228236154),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]),((113,212,6,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11481507154207839,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]),((113,222,0,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(577784450305900,5439393586742556),(-7147637748441801,-4305441243766195),(0,4856883599419650),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]),((113,222,1,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-7692207250775919,-4305441243766195),(0,5439393586742556),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]),((113,222,2,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-8155594505939085,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L155S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L155S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L155S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L174S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L174S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L174S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L209S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L209S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L209S0O0.localLedger at h
  simp at h
theorem linksP113L209S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L209S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L209S1O0.localLedger at h
  simp at h
theorem linksP113L209S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L209S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L209S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L212S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L212S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L212S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L212S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L212S11O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L212S11O0.localLedger at h
  simp at h
theorem linksP113L212S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L212S14O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L212S14O0.localLedger at h
  simp at h
theorem linksP113L212S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L212S17O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L212S17O0.localLedger at h
  simp at h
theorem linksP113L222S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L222S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L222S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L222S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L222S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L222S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L222S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L222S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L222S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L222S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L222S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L222S4O0.localLedger at h
  simp at h
theorem linksP113L222S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L222S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L222S5O0.localLedger at h
  simp at h
theorem linksP113L222S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L222S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L222S6O0.localLedger at h
  simp at h
theorem linksP113L222S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L222S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L222S7O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0003
