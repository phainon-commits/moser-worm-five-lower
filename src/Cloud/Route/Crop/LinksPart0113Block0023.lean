import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0023
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0023
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,2199,8,0),[(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9388563350610786,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((113,2199,9,0),[(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9643279019199517,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((113,2279,0,0),[(60131020892241743,61310060517579817),(84890853024341283,85332992883843060),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-5381801554707744,-4305441243766195),(0,339962099171409),(-8593234141600620,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,2354,0,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-7058777764626109,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]),((113,2354,1,0),[(56593902016227524,58951981266903670),(99039328528398163,106113566280426603),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-255646652703701),(0,5439393586742556),(-4305441243766195,0)]),((113,2356,0,0),[(58951981266903670,61310060517579817),(109650685156440823,113187804032455044),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-4180169837107197,0)]),((113,2358,0,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4718891865685136),(0,5439393586742556),(-4305441243766195,0)]),((113,2358,5,0),[(61310060517579817,66026219018932111),(99039328528398163,106113566280426603),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,-1242525843368950),(0,5439393586742556),(-4305441243766195,0)]),((113,2358,6,0),[(61310060517579817,66026219018932111),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,-1242530887400533),(0,5439393586742556),(-4305441243766195,0)]),((113,2358,7,0),[(61310060517579817,66026219018932111),(106113566280426603,113187804032455044),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,-346514161089289),(0,5439393586742556),(-4305441243766195,0)]),((113,2358,8,0),[(61310060517579817,66026219018932111),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,-346518484544932),(0,5439393586742556),(-4305441243766195,0)]),((113,2541,3,0),[(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12826567351013059,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((113,2563,10,0),[(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6988670769658788,-6458161865649292),(3399620991714097,4079545190056917),(-9149062643003164,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]),((113,2563,15,0),[(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6988670769658788,-6458161865649292),(4079545190056917,4759469388399736),(-9149062643003164,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]),((113,2647,2,0),[(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(0,1768559438007110),(16318180760227669,17678029156913308),(-8610882487532389,-6519061341250446),(5439393586742556,6799241983428195),(-12847990073720535,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((113,2650,0,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-12327380441979969,-10763603109415486),(1359848396685639,2719696793371278),(-3498171010560034,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L2199S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2199S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2199S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L2199S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2199S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2199S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L2279S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2279S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2279S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L2354S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2354S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2354S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L2354S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2354S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2354S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L2356S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2356S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2356S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L2358S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2358S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2358S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L2358S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2358S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2358S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L2358S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2358S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2358S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L2358S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2358S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2358S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L2358S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2358S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2358S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L2541S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2541S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2541S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L2563S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2563S10O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2563S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L2563S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2563S15O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2563S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L2647S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2647S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2647S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L2650S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2650S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2650S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0023
