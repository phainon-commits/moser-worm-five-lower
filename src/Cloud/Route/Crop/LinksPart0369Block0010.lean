import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0010
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,1471,1,0),[(56593902016227524,61310060517579817),(208247873825337209,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7701364329826259,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2421810699618486,-2152720621883098)]),((369,1471,2,0),[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-7662793340889637,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]),((369,1471,4,0),[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-8527620658197504,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]),((369,1475,0,0),[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,4421398595017775),(16318180760227669,19037877553598947),(-7648864607962105,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2959990855089260,-2690900777353873)]),((369,1476,0,0),[(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7360541998090025,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]),((369,1476,1,0),[(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7360541998090025,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]),((369,1476,2,0),[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7380473128600916,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]),((369,1476,3,0),[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7616214591527580,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]),((369,1477,0,0),[(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7223776684606038,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]),((369,1477,1,0),[(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7360541998090025,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]),((369,1477,2,0),[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-7620208023389162,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]),((369,1477,3,0),[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-7620208023389162,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]),((369,1484,0,0),[(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7345928718019133,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]),((369,1484,1,0),[(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7671671557051050,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]),((369,1513,0,0),[(56593902016227524,61310060517579817),(208247873825337209,208690013684838987),(4421398595017775,5305678314021330),(17678029156913308,19037877553598947),(-7015836482611087,-6458161865649292),(8839014578456653,9518938776799473),(-8610882487532389,-7546338180861179),(4079545190056917,4419507289228326),(-2421810699618486,-2152720621883098)]),((369,1567,2,0),[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8080068779900112,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L1471S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1471S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1471S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L1471S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1471S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1471S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L1471S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1471S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1471S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L1475S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1475S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1475S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L1476S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1476S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1476S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L1476S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1476S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1476S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L1476S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1476S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1476S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L1476S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1476S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1476S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L1477S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1477S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1477S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L1477S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1477S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1477S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L1477S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1477S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1477S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L1477S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1477S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1477S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L1484S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1484S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1484S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L1484S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1484S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1484S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L1513S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1513S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1513S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L1567S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1567S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1567S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0010
