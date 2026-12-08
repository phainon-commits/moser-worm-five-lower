import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0011
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,1567,3,0),[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8232225595470601,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,1605,0,0),[(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7498837814871378,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]),((369,1605,1,0),[(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9722798897676013,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]),((369,1605,2,0),[(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9722798897676013,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]),((369,1605,3,0),[(66026219018932111,70742377520284405),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4405626519636827),(6799241983428195,8159090380113834),(-9903081953927326,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]),((369,1605,4,0),[(66026219018932111,70742377520284405),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4515489130386754),(6799241983428195,8159090380113834),(-9594203474204046,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]),((369,1610,0,0),[(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8023791078380550,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(4759469388399736,5099431487571146),(-3229080932824647,-2152720621883098)]),((369,1610,1,0),[(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-9855450443116374,-8610882487532389),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]),((369,1616,2,0),[(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5159003797398111),(6799241983428195,8159090380113834),(-9646319849667917,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]),((369,1616,3,0),[(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-6458161865649292,-5310700885518638),(6799241983428195,8159090380113834),(-9531060125124550,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]),((369,1622,0,0),[(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6681341528207323),(7819128280942424,8159090380113834),(-9665234247526933,-9149062643003164),(4079545190056917,4249526239642621),(-2690900777353873,-2152720621883098)]),((369,1622,1,0),[(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8322085738691539,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-9149062643003164),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]),((369,1626,0,0),[(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8261403156448438,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(4759469388399736,5099431487571146),(-3229080932824647,-2152720621883098)]),((369,1626,1,0),[(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-9855516015526949,-8610882487532389),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]),((369,1626,2,0),[(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-9769007271004715,-8610882487532389),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]),((369,1659,1,0),[(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-9884407507856456,-8610882487532389),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L1567S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1567S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1567S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L1605S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1605S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1605S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L1605S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1605S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1605S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L1605S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1605S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1605S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L1605S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1605S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1605S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L1605S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1605S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1605S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L1610S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1610S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1610S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L1610S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1610S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1610S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L1616S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1616S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1616S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L1616S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1616S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1616S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L1622S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1622S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1622S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L1622S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1622S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1622S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L1626S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1626S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1626S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L1626S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1626S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1626S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L1626S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1626S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1626S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L1659S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1659S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1659S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0011
