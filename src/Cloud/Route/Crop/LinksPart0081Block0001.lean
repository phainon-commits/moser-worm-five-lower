import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0081Block0001
import Cloud.Route.Crop.Target0081
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0081Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((81,32,5,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,-2268350001883879),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((81,35,1,0),[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,10878787173485113),(-5999310636030813,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((81,36,0,0),[(58951981266903670,61310060517579817),(84448713164839505,84890853024341283),(5305678314021330,7074237752028440),(6799241983428195,8159090380113834),(-6122502460525875,-4305441243766195),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]),((81,36,2,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,9518938776799473),(-5753435713654595,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((81,36,3,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(9518938776799473,10878787173485113),(-5911019907208020,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((81,38,2,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,9518938776799473),(-4886915042886837,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4255796443777824,-2152720621883098)]),((81,38,3,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(9518938776799473,10878787173485113),(-5044499236440262,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2019476042443804),(-3741561026805853,-2152720621883098)]),((81,38,5,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6291518591373418,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]),((81,39,2,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-3147023185886134),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]),((81,39,4,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-4305441243766195,-3147023185886134),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]),((81,44,2,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-3147021744734253),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]),((81,49,0,0),[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5513329722257054,-4305441243766195),(-339962099171410,-169981049585705),(-6996342021120067,-6727251943384680),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((81,49,1,0),[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5615946221350527,-4305441243766195),(-509943148757115,-339962099171410),(-6996342021120067,-6727251943384680),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((81,49,2,0),[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5719856154256980,-4305441243766195),(-679924198342820,-509943148757115),(-6996342021120067,-6727251943384680),(1359848396685639,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0081.rows batchQueries = true := by native_decide
theorem linksP81L32S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L32S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L32S0O0.localLedger at h
  simp at h
theorem linksP81L32S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L32S5O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L32S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP81L35S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L35S1O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L35S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP81L36S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L36S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L36S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP81L36S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L36S1O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L36S1O0.localLedger at h
  simp at h
theorem linksP81L36S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L36S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L36S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP81L36S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L36S3O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L36S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP81L38S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L38S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L38S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP81L38S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L38S3O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L38S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP81L38S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L38S5O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L38S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP81L39S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L39S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L39S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP81L39S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L39S4O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L39S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP81L44S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L44S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L44S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP81L49S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L49S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L49S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP81L49S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L49S1O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L49S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP81L49S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L49S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L49S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0081Block0001
