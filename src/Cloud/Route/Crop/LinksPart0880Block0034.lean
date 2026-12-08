import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0034
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0034
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,18027,0,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(19037877553598947,20397725950284586),(-11929905709235176,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10866677174231099),(8159090380113834,8839014578456653),(-4305441243766195,-2152720621883098)]),((880,18048,0,0),[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12375270639553517,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,8839014578456653),(-4305441243766195,-2152720621883098)]),((880,18048,1,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12367000589485784,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]),((880,18308,4,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8075208495182254,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]),((880,18308,5,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8461561858863233,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]),((880,20189,0,0),[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(17678029156913308,18017991256084717),(-10763603109415486,-9687242798473938),(12238635570170752,13598483966856391),(-12859136662942262,-10763603109415486),(5439393586742556,6119317785085375),(-4305441243766195,-2391213964326069)]),((880,20189,11,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10328425681742228,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8738818584018908),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((880,20189,13,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10701051353183041,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8665662111671901),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((880,20190,0,0),[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(17678029156913308,17848010206499012),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12699808675613119,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2803727837522518)]),((880,20190,1,0),[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(17678029156913308,17848010206499012),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-12535995823631055,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2654225623716387)]),((880,20190,2,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12595010272572178,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2554502237023537)]),((880,20190,4,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12878447377568487,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2281595628819931)]),((880,20190,12,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10762942341278158,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]),((880,20190,33,0),[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10545583491166510,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8828674403784204),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]),((880,20229,3,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10544346982852819,-8610882487532389),(16318180760227669,19037877553598947),(-10763603109415486,-8817308038900661),(5439393586742556,6799241983428195),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L18027S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L18027S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L18027S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L18027S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L18027S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L18027S1O0.localLedger at h
  simp at h
theorem linksP880L18048S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L18048S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L18048S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L18048S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L18048S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L18048S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L18308S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L18308S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L18308S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L18308S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L18308S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L18308S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L20189S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20189S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20189S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L20189S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20189S11O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20189S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L20189S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20189S13O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20189S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L20190S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20190S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20190S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L20190S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20190S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20190S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L20190S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20190S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20190S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L20190S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20190S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20190S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L20190S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20190S12O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20190S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L20190S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20190S33O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20190S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L20229S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20229S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20229S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0034
