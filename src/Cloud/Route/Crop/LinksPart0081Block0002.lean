import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0081Block0002
import Cloud.Route.Crop.Target0081
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0081Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((81,49,3,0),[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5513329722257054,-4305441243766195),(-339962099171410,-169981049585705),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,0)]),((81,49,4,0),[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5615946221350527,-4305441243766195),(-509943148757115,-339962099171410),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,0)]),((81,49,5,0),[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5719856154256980,-4305441243766195),(-679924198342820,-509943148757115),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,0)]),((81,50,0,0),[(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5441982616096340,-4305441243766195),(-509943148757115,-339962099171410),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((81,50,1,0),[(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5661063642705494,-4305441243766195),(-679924198342820,-509943148757115),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((81,50,2,0),[(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5543209844776761,-4305441243766195),(-679924198342820,-509943148757115),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((81,50,3,0),[(58951981266903670,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5961227477005827,-4305441243766195),(-679924198342820,-339962099171410),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((81,51,0,0),[(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5340323762427631,-4305441243766195),(-339962099171410,-169981049585705),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((81,51,1,0),[(58951981266903670,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5755647881791559,-4305441243766195),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((81,54,2,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2793806227399436),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]),((81,54,3,0),[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-4305441243766195,-2793806227399436),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]),((81,55,0,0),[(61310060517579817,61899580330248853),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,9518938776799473),(-5453451302763416,-4305441243766195),(-1359848396685640,0),(-7534522176590841,-7265432098855454),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((81,64,0,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,15862668679516909),(-8181012101660024,-4305441243766195),(-4984385909190061,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((81,68,0,0),[(56593902016227524,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6443259634626308,-4305441243766195),(-1019886297514230,-679924198342820),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-3212488230645532,0)]),((81,68,1,0),[(56593902016227524,66026219018932111),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-6535284387972146,-4305441243766195),(-1019886297514230,-679924198342820),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-3268829342847848,0)]),((81,68,2,0),[(56593902016227524,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6443250987715023,-4305441243766195),(-1019886297514230,-679924198342820),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0081.rows batchQueries = true := by native_decide
theorem linksP81L49S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L49S3O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L49S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP81L49S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L49S4O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L49S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP81L49S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L49S5O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L49S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP81L50S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L50S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L50S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP81L50S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L50S1O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L50S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP81L50S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L50S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L50S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP81L50S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L50S3O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L50S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP81L51S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L51S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L51S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP81L51S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L51S1O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L51S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP81L54S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L54S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L54S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP81L54S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L54S3O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L54S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP81L55S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L55S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L55S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP81L64S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L64S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L64S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP81L68S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L68S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L68S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP81L68S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L68S1O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L68S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP81L68S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L68S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L68S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0081Block0002
