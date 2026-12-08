import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0848Block0003
import Cloud.Route.Crop.Target0848
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0848Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((848,820,3,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-94519387251430)]),((848,832,3,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-310442129513903)]),((848,836,5,0),[(68384298269608258,69563337894946331),(343984810692382908,344869090411386463),(0,3537118876014220),(1359848396685639,2039772595028458),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10733842602501881,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1023397979323671)]),((848,848,3,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(1359848396685639,2039772595028458),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2418338604449767),(-2152720621883098,-1210961734876576)]),((848,848,4,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(1359848396685639,2039772595028458),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-721450719570899)]),((848,849,1,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(1359848396685639,2039772595028458),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-508388663791733)]),((848,850,12,0),[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-106774942845401)]),((848,860,2,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9089071813662826),(0,2719696793371278),(-2152720621883098,-1039512219078373)]),((848,860,3,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-91059181585729)]),((848,860,6,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(2039772595028458,2719696793371278),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-516147825517737)]),((848,983,2,0),[(66026219018932111,70742377520284405),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(0,1359848396685639),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-755350214686043)]),((848,1001,4,0),[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-10763603109415486,-8817377934766878),(0,2719696793371278),(-2152720621883098,0)]),((848,1020,1,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-12916323731298583,-11839963420357035),(2719696793371278,5311754367543473),(-4305441243766195,-2152720621883098)]),((848,1025,1,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-12916323731298583,-11839963420357035),(2719696793371278,5210162527437220),(-4305441243766195,-2152720621883098)]),((848,1076,2,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-228734582482415)]),((848,1076,3,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-186237175246667)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0848.rows batchQueries = true := by native_decide
theorem linksP848L820S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L820S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L820S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP848L832S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L832S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L832S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP848L836S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L836S5O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L836S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP848L848S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L848S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L848S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP848L848S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L848S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L848S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP848L849S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L849S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L849S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP848L850S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L850S12O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L850S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP848L860S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L860S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L860S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP848L860S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L860S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L860S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP848L860S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L860S6O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L860S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP848L983S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L983S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L983S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP848L1001S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1001S4O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1001S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP848L1020S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1020S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1020S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP848L1025S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1025S1O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1025S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP848L1076S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1076S2O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1076S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP848L1076S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P848L1076S3O0.localLedger k = some b → Target0848.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P848L1076S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0848Block0003
