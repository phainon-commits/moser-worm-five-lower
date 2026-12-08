import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0081Block0004
import Cloud.Route.Crop.Target0081
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0081Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((81,86,6,0),[(58951981266903670,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-5243446650699279,-4305441243766195),(-2719696793371279,-1359848396685640),(-6996342021120067,-6727251943384680),(0,2719696793371278),(-2152720621883098,0)]),((81,86,7,0),[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-5474897083900985,-4305441243766195),(-2719696793371279,-1359848396685640),(-6996342021120067,-6727251943384680),(0,2719696793371278),(-2152720621883098,0)]),((81,87,0,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(11558711371827932,11898673470999342),(-6298287681757341,-4305441243766195),(-1359848396685640,0),(-6996342021120067,-6727251943384680),(0,2719696793371278),(-2152720621883098,0)]),((81,87,1,0),[(57772941641565597,58951981266903670),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-6417343400354627,-4305441243766195),(-1359848396685640,0),(-6996342021120067,-6727251943384680),(0,2719696793371278),(-2152720621883098,0)]),((81,87,2,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(11558711371827932,11898673470999342),(-5398748059673583,-4305441243766195),(-2661996314657438,-1359848396685640),(-6996342021120067,-6727251943384680),(0,2719696793371278),(-2152720621883098,0)]),((81,98,0,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-5932203398703290,-4305441243766195),(-10878787173485114,-5439393586742557),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]),((81,121,0,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,15044249335073229),(-7276829808792402,-4305441243766195),(-4165534939758094,0),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]),((81,225,0,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,8159090380113834),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-7034662970205376,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((81,225,9,0),[(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,10878787173485113),(-4283923405034589,0),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((81,245,2,0),[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,12238635570170752),(-7371303079183649,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((81,245,4,0),[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-7481857442836340,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((81,245,5,0),[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4561061235160101),(0,2719696793371278),(-2152720621883098,0)]),((81,245,7,0),[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8508858301861908,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-5000606794183938),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((81,249,2,0),[(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6232344895149472,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4408593130783368),(0,2719696793371278),(-2152720621883098,0)]),((81,249,3,0),[(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6232344895149472,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4408593130783368),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0081.rows batchQueries = true := by native_decide
theorem linksP81L86S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L86S6O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L86S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP81L86S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L86S7O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L86S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP81L87S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L87S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L87S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP81L87S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L87S1O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L87S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP81L87S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L87S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L87S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP81L87S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L87S3O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L87S3O0.localLedger at h
  simp at h
theorem linksP81L98S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L98S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L98S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP81L121S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L121S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L121S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP81L225S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L225S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L225S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP81L225S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L225S9O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L225S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP81L245S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L245S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L245S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP81L245S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L245S4O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L245S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP81L245S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L245S5O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L245S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP81L245S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L245S7O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L245S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP81L249S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L249S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L249S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP81L249S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L249S3O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L249S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0081Block0004
