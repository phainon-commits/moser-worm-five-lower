import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0371Block0001
import Cloud.Route.Crop.Target0371
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0371Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((371,517,0,0),[(68384298269608258,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-4720060639860431),(5439393586742556,10878787173485113),(-12370787936628417,-8610882487532389),(5439393586742556,6799241983428195),(0,538180155470774)]),((371,517,4,0),[(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8391731565057017,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]),((371,517,5,0),[(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-7827895303229039,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]),((371,542,0,0),[(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(5305678314021330,7074237752028440),(8159090380113834,10878787173485113),(-8100669325459615,-4305441243766195),(2719696793371278,5439393586742556),(-11512769341381194,-8610882487532389),(5439393586742556,6119317785085375),(0,1076360310941548)]),((371,542,1,0),[(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12434222398387826,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]),((371,542,2,0),[(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6795926073094556,-4305441243766195),(0,5439393586742556),(-8610882487532389,-5258581627751005),(5439393586742556,6799241983428195),(0,2152720621883097)]),((371,542,3,0),[(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-7676108143115965,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]),((371,1011,0,0),[(73100456770960552,75458536021636699),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8409882872995172,-4305441243766195),(10878787173485113,16318180760227669),(-11799285467370743,-8610882487532389),(8159090380113834,8839014578456653),(0,1076360310941548)]),((371,1011,2,0),[(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12062254612780579,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]),((371,1011,3,0),[(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8468795720728701,-4305441243766195),(16318180760227669,21757574346970226),(-12846747800799321,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]),((371,1011,4,0),[(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-6535169095821685,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4427711451633511),(8159090380113834,9518938776799473),(0,2152720621883097)]),((371,1011,5,0),[(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-7192332191719767,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0371.rows batchQueries = true := by native_decide
theorem linksP371L517S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L517S0O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L517S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP371L517S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L517S4O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L517S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP371L517S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L517S5O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L517S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP371L542S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L542S0O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L542S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP371L542S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L542S1O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L542S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP371L542S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L542S2O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L542S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP371L542S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L542S3O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L542S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP371L1011S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L1011S0O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L1011S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP371L1011S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L1011S2O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L1011S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP371L1011S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L1011S3O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L1011S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP371L1011S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L1011S4O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L1011S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP371L1011S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L1011S5O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L1011S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0371Block0001
