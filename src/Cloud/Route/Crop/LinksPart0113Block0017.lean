import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0017
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,1306,0,0),[(61310060517579817,62489100142917890),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6753069098464558,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((113,1306,1,0),[(61310060517579817,62489100142917890),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6753032349091599,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,0)]),((113,1306,2,0),[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7673048577673114,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((113,1306,3,0),[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-1478848090503560),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((113,1306,4,0),[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-165686349427049),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((113,1306,5,0),[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-1478853134535142),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((113,1308,1,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8109532409526280,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((113,1314,0,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(8159090380113834,10878787173485113),(-6782099661950558,-4305441243766195),(0,4486746797276906),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]),((113,1314,1,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8259309883341637,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]),((113,1332,2,0),[(58951981266903670,61310060517579817),(83564433445835949,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2684228244145960),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)]),((113,1332,3,0),[(58951981266903670,61310060517579817),(83122293586334172,83564433445835949),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2680804067277277),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)]),((113,1333,2,0),[(58951981266903670,60131020892241743),(84448713164839505,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2237518719122872),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)]),((113,1333,3,0),[(58951981266903670,60131020892241743),(84006573305337727,84448713164839505),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2226651713366012),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)]),((113,1334,1,0),[(60131020892241743,60720540704910780),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(0,2487912373221208),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)]),((113,1348,2,0),[(58951981266903670,60131020892241743),(84448713164839505,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6189071787913905,-5919981710178518),(0,2348390856765270),(-8072702332061615,-7803612254326228),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L1306S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1306S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1306S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L1306S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1306S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1306S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L1306S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1306S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1306S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L1306S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1306S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1306S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L1306S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1306S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1306S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L1306S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1306S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1306S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L1308S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1308S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1308S0O0.localLedger at h
  simp at h
theorem linksP113L1308S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1308S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1308S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L1314S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1314S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1314S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L1314S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1314S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1314S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L1332S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1332S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1332S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L1332S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1332S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1332S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L1333S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1333S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1333S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L1333S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1333S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1333S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L1334S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1334S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1334S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L1348S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1348S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1348S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0017
