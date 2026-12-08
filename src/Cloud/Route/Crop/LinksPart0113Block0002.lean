import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0002
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,89,0,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-6209212245735476,-4305441243766195)]),((113,89,1,0),[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-8535210484577518,-4305441243766195)]),((113,135,3,0),[(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13651677963639101,-12916323731298583),(5439393586742556,8158641101015009),(-2152720621883098,0)]),((113,151,0,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(12468238626805310,16318180760227669),(-10733557975005432,-8610882487532389),(10878787173485113,14724081592092027),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-8085945797269845,-4305441243766195)]),((113,151,1,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(11504462541940501,16318180760227669),(-11266802905860548,-8610882487532389),(10878787173485113,15688114201991611),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((113,151,2,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-11773730962221133,-8610882487532389),(10878787173485113,16318180760227669),(-14530864197710906,-13992684042240132),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((113,151,3,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12254364481941337,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-14530864197710906),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((113,151,10,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-16147502260685673,-12916323731298583),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((113,151,12,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12870353148030206,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]),((113,151,13,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12870353148030206,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((113,153,0,0),[(66026219018932111,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-11765134491252408,-8610882487532389),(14958332363542030,16318180760227669),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)]),((113,155,1,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-11011599407360180,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,155,2,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(19037877553598947,21757574346970226),(-12371883932633734,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,155,3,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11011599407360180,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,155,4,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10410239874012891,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-13544132725113433),(2719696793371278,5439393586742556),(-2152720621883098,-6748914257592)]),((113,155,5,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12371883932633734,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L89S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L89S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L89S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L89S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L89S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L89S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L135S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L135S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L135S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L151S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L151S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L151S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L151S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L151S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L151S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L151S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L151S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L151S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L151S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L151S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L151S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L151S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L151S10O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L151S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L151S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L151S12O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L151S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L151S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L151S13O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L151S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L153S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L153S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L153S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L155S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L155S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L155S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L155S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L155S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L155S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L155S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L155S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L155S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L155S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L155S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L155S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L155S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L155S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L155S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0002
