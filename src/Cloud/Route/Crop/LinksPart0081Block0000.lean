import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0081Block0000
import Cloud.Route.Crop.Target0081
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0081Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((81,27,0,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-8471822860254234,-4305441243766195),(-5439393586742557,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((81,27,4,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-7850064542610748,-4305441243766195),(-5439393586742557,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((81,27,5,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-8290845889372336,-4305441243766195),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]),((81,29,0,0),[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,-316747168992221),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((81,29,4,0),[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-8263710440609533,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((81,29,5,0),[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8263706117153891,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((81,29,6,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-7329143622063938,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((81,29,7,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-7329139298608296,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((81,31,0,0),[(66026219018932111,75458536021636699),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-6057112355664277,-4305441243766195),(-1019886297514230,-679924198342820),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4247633038949267,-538262301127977)]),((81,31,1,0),[(66026219018932111,75458536021636699),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-6041411726499353,-4305441243766195),(-1019886297514230,-679924198342820),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4257897643219970,-374236879243501)]),((81,31,2,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,-1557940667447411),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((81,31,3,0),[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-7880703431595675,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((81,31,4,0),[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-7880701269867854,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((81,31,5,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-7336559069066381,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((81,31,6,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-7336556186762620,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((81,31,7,0),[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,-2467118713309682),(-1359848396685640,-679924198342820),(-8583773700079380,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0081.rows batchQueries = true := by native_decide
theorem linksP81L27S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L27S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L27S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP81L27S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L27S4O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L27S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP81L27S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L27S5O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L27S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP81L29S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L29S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L29S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP81L29S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L29S4O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L29S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP81L29S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L29S5O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L29S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP81L29S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L29S6O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L29S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP81L29S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L29S7O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L29S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP81L31S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L31S0O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L31S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP81L31S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L31S1O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L31S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP81L31S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L31S2O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L31S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP81L31S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L31S3O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L31S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP81L31S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L31S4O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L31S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP81L31S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L31S5O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L31S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP81L31S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L31S6O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L31S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP81L31S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L31S7O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L31S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0081Block0000
