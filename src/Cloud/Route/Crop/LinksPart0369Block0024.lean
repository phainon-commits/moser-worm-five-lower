import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0024
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0024
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,3275,4,0),[(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-7180014666594923,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((369,3275,5,0),[(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-6996306712898987,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((369,3307,5,0),[(73100456770960552,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,16731127699564287),(-7572265223771967,-7534522176590841),(9518938776799473,10878787173485113),(-10208609034951902,-9844125151061432),(2719696793371278,4079545190056917),(-2959990855089260,-2690900777353873)]),((369,3333,1,0),[(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,7958517471031995),(10878787173485113,13598483966856391),(-8204090707878492,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,3333,2,0),[(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8447105664347344,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((369,3333,3,0),[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-7920018054902768,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((369,3333,4,0),[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-7694241436655609,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((369,3366,0,0),[(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8090912727226880,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((369,3366,2,0),[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8201099597149977,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((369,3366,3,0),[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-7673568112926128,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((369,3534,0,0),[(56593902016227524,61310060517579817),(211342852841849652,212227132560853208),(7074237752028440,7516377611530217),(12238635570170752,13598483966856391),(-5783215676118590,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4612337419077490),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]),((369,3534,1,0),[(56593902016227524,61310060517579817),(211342852841849652,212227132560853208),(7074237752028440,7516377611530217),(10878787173485113,12238635570170752),(-5869887270803350,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4530041882078654),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]),((369,3534,2,0),[(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-5532600805206557,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4488675779069300),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]),((369,3535,2,0),[(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-6148710528053410,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,3535,3,0),[(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-5754079908545294,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4313753807814409),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,3535,4,0),[(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8185968943553893,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L3275S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3275S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3275S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L3275S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3275S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3275S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L3307S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3307S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3307S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L3333S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3333S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3333S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L3333S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3333S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3333S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L3333S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3333S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3333S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L3333S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3333S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3333S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L3366S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3366S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3366S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L3366S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3366S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3366S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L3366S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3366S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3366S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L3534S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3534S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3534S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L3534S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3534S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3534S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L3534S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3534S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3534S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L3535S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3535S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3535S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L3535S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3535S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3535S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L3535S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3535S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3535S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0024
