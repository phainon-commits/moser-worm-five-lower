import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0371Block0000
import Cloud.Route.Crop.Target0371
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0371Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((371,311,0,0),[(68384298269608258,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-5814570097012312),(0,5439393586742556),(0,538180155470774)]),((371,311,1,0),[(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4927106607113371),(0,5439393586742556),(0,2152720621883097)]),((371,313,0,0),[(68384298269608258,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-10553509105934742,-8610882487532389),(0,5439393586742556),(0,538180155470774)]),((371,313,3,0),[(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-11231156014089985,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]),((371,313,4,0),[(66026219018932111,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-10123769864883526,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]),((371,313,5,0),[(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-11908296357359142,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]),((371,313,6,0),[(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12676193240319069,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]),((371,313,7,0),[(66026219018932111,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4460525759382443),(0,5439393586742556),(0,2152720621883097)]),((371,417,0,0),[(68384298269608258,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-3767261088295421),(2719696793371278,5439393586742556),(-8354216219873051,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]),((371,417,1,0),[(68384298269608258,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-7552846422754685,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]),((371,508,0,0),[(68384298269608258,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5988601436404896,-4305441243766195),(8159090380113834,10878787173485113),(-8027658409452565,-6518767346266771),(5439393586742556,6799241983428195),(0,538180155470774)]),((371,508,1,0),[(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7057189615253514,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-5758109369203894),(5439393586742556,6799241983428195),(0,2152720621883097)]),((371,508,2,0),[(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7745764778120549,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-5021813344109300),(5439393586742556,6799241983428195),(0,2152720621883097)]),((371,508,3,0),[(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7848678154501458,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-5458035606896108),(5439393586742556,6799241983428195),(0,2152720621883097)]),((371,508,4,0),[(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8571356014898824,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]),((371,508,5,0),[(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4576046332416228),(5439393586742556,6799241983428195),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0371.rows batchQueries = true := by native_decide
theorem linksP371L311S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L311S0O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L311S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP371L311S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L311S1O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L311S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP371L313S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L313S0O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L313S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP371L313S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L313S3O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L313S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP371L313S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L313S4O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L313S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP371L313S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L313S5O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L313S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP371L313S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L313S6O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L313S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP371L313S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L313S7O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L313S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP371L417S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L417S0O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L417S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP371L417S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L417S1O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L417S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP371L508S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L508S0O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L508S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP371L508S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L508S1O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L508S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP371L508S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L508S2O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L508S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP371L508S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L508S3O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L508S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP371L508S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L508S4O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L508S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP371L508S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P371L508S5O0.localLedger k = some b → Target0371.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P371L508S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0371Block0000
