import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0238
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0238
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,30876,0,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-20397725950284588,-19037877553598949),(-6996342021120067,-6727251943384680),(-18442943880048983,-18357953355256130),(-8610882487532389,-8341792409797002),(-5439393586742557,-4079545190056918),(-1076360310941549,-283388105832362)]),((768,30876,1,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6996342021120067,-6727251943384680),(-18697915454427540,-18357953355256130),(-8610882487532389,-8341792409797002),(-5439393586742557,-4079545190056918),(-1076360310941549,-11844106732014)]),((768,30876,2,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6996342021120067,-6727251943384680),(-18697915454427540,-18357953355256130),(-8610882487532389,-8341792409797002),(-4079545190056918,-2719696793371279),(-1076360310941549,-216128826981420)]),((768,30876,3,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6996342021120067,-6727251943384680),(-18697915454427540,-18357953355256130),(-8610882487532389,-8341792409797002),(-4079545190056918,-2719696793371279),(-1076360310941549,-86872635372125)]),((768,30876,13,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6996342021120067,-6727251943384680),(-18697915454427540,-18357953355256130),(-8610882487532389,-8341792409797002),(-4079545190056918,-2719696793371279),(-1076360310941549,-51669618380836)]),((768,30878,0,0),[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6996342021120067,-6727251943384680),(-18527934404841835,-18357953355256130),(-8341792409797002,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,-49652726323715)]),((768,30878,1,0),[(70742377520284405,71331897332953441),(343100530973379353,344869090411386463),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6996342021120067,-6727251943384680),(-18527934404841835,-18357953355256130),(-8341792409797002,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,-58042391997550)]),((768,30887,3,0),[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6996342021120067,-6727251943384680),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,-87762546658494)]),((768,30892,1,0),[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,-47364897713010)]),((768,30893,4,0),[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,-32148495580021)]),((768,30943,0,0),[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6151391070551621,-4305441243766195),(-19207858603184654,-19037877553598949),(-6458161865649292,-4385695389125936),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((768,30943,1,0),[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6280415236708114,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-4330999351795506),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((768,30943,2,0),[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6284872719475300,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((768,30943,3,0),[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6284872719475300,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((768,30943,4,0),[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6393563673746170,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((768,30943,5,0),[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6393563673746170,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L30876S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30876S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30876S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L30876S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30876S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30876S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L30876S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30876S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30876S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L30876S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30876S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30876S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L30876S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30876S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30876S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L30878S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30878S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30878S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L30878S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30878S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30878S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L30887S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30887S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30887S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L30892S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30892S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30892S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L30893S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30893S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30893S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L30943S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30943S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30943S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L30943S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30943S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30943S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L30943S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30943S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30943S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L30943S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30943S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30943S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L30943S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30943S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30943S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L30943S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30943S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30943S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0238
