import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0081Block0003
import Cloud.Route.Crop.Target0081
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0081Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((81,68,3,0),[(56593902016227524,66026219018932111),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6535251962054829,-4305441243766195),(-1019886297514230,-679924198342820),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]),((81,68,4,0),[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6903325755280266,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((81,68,5,0),[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-7381374569102330,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((81,68,6,0),[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6903322872976505,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((81,69,0,0),[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-8392122117216703,-4305441243766195),(-339962099171410,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]),((81,69,1,0),[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8108872361964893,-4305441243766195),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((81,69,2,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7630834356781935,-4305441243766195),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((81,80,0,0),[(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(-5112711476972357,-4843621399236970),(-1146594847850317,0),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((81,80,1,0),[(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(-6406492967844396,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]),((81,81,0,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,12578597669342161),(-5842088171599458,-4305441243766195),(-679924198342820,0),(-7534522176590841,-7265432098855454),(0,2302566550412790),(-4035472423671515,-2152720621883098)]),((81,86,0,0),[(58951981266903670,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(11218749272656522,11558711371827932),(-6264246233181943,-4305441243766195),(-1359848396685640,0),(-6996342021120067,-6727251943384680),(0,2719696793371278),(-2152720621883098,0)]),((81,86,1,0),[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(11218749272656522,11558711371827932),(-6143989314492045,-4305441243766195),(-1359848396685640,0),(-6996342021120067,-6727251943384680),(0,2719696793371278),(-2152720621883098,0)]),((81,86,2,0),[(58951981266903670,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-6270418686687232,-4305441243766195),(-1359848396685640,0),(-6996342021120067,-6727251943384680),(0,2719696793371278),(-2152720621883098,0)]),((81,86,3,0),[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-6191130833663538,-4305441243766195),(-1359848396685640,0),(-6996342021120067,-6727251943384680),(0,2719696793371278),(-2152720621883098,0)]),((81,86,4,0),[(58951981266903670,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(11218749272656522,11558711371827932),(-5187857099202779,-4305441243766195),(-2719696793371279,-1359848396685640),(-6996342021120067,-6727251943384680),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0081.rows batchQueries = true := by native_decide
theorem linksP81L68S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L68S3O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L68S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP81L68S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L68S4O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L68S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP81L68S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L68S5O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L68S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP81L68S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L68S6O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L68S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP81L69S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L69S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L69S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP81L69S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L69S1O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L69S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP81L69S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L69S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L69S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP81L80S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L80S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L80S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP81L80S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L80S1O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L80S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP81L81S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L81S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L81S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP81L86S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L86S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L86S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP81L86S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L86S1O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L86S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP81L86S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L86S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L86S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP81L86S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L86S3O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L86S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP81L86S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L86S4O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L86S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP81L86S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L86S5O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L86S5O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0081Block0003
