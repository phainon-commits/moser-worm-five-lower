import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0753Block0004
import Cloud.Route.Crop.Target0753
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0753Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((753,487,3,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-4380136866321850),(0,5439393586742556),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]),((753,518,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-6376862164600059,-4305441243766195),(8159090380113834,10878787173485113),(-9687242798473938,-9149062643003164),(0,4507612514782469),(-8146655040822740,-4305441243766195)]),((753,518,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-6969837076305095,-4305441243766195),(8159090380113834,10878787173485113),(-10225422953944712,-9687242798473938),(0,4613342622514320),(-8318717766746206,-4305441243766195)]),((753,518,2,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-7562813429162012,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,4712989628157490),(-8488463841021353,-4305441243766195)]),((753,518,3,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-7805713814056344,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,525,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-7170744457121944,-4305441243766195),(5439393586742556,10878787173485113),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,525,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-7742968943471877,-4305441243766195),(5439393586742556,10878787173485113),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,525,2,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-8315194870973692,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,544,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-7048997387387341,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,544,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-7363861691447352,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0753.rows batchQueries = true := by native_decide
theorem linksP753L487S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L487S3O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L487S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP753L494S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L494S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L494S0O0.localLedger at h
  simp at h
theorem linksP753L494S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L494S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L494S1O0.localLedger at h
  simp at h
theorem linksP753L494S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L494S2O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L494S2O0.localLedger at h
  simp at h
theorem linksP753L494S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L494S3O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L494S3O0.localLedger at h
  simp at h
theorem linksP753L518S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L518S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L518S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP753L518S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L518S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L518S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP753L518S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L518S2O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L518S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP753L518S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L518S3O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L518S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP753L518S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L518S4O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L518S4O0.localLedger at h
  simp at h
theorem linksP753L525S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L525S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L525S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP753L525S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L525S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L525S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP753L525S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L525S2O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L525S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP753L525S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L525S5O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L525S5O0.localLedger at h
  simp at h
theorem linksP753L544S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L544S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L544S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP753L544S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L544S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L544S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0753Block0004
