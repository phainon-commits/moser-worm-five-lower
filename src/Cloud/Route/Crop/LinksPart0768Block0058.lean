import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0058
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0058
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,26181,15,0),[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-19037877553598949,-17932709697424946),(-11131115573983368,-10763603109415486),(-18981157058164024,-17678029156913310),(-10763603109415486,-10085127538928805),(-2719696793371279,0),(-8610882487532389,-7761090707796475)]),((768,26182,0,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16624962363964446),(-9332754023452470,-8610882487532389),(-18017991256084720,-17678029156913310),(-10763603109415486,-9708967442500431),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,26182,1,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8293803853607593,-4305441243766195)]),((768,26182,2,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16393333948505467),(-9398822190273966,-8610882487532389),(-19037877553598949,-17678029156913310),(-10763603109415486,-9624309136993091),(-2719696793371279,0),(-5954659427309270,-4305441243766195)]),((768,26182,3,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-9539982296418325),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,26182,4,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10145937663113354,-8610882487532389),(-19037877553598949,-17678029156913310),(-12833634039260359,-9568762820053014),(-5439393586742557,-2719696793371279),(-2152720621883098,-304266793704852)]),((768,26182,5,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-9747693355264235),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,26182,6,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10106336971157930,-8610882487532389),(-19037877553598949,-17678029156913310),(-12785219982978156,-9571081633429154),(-2719696793371279,0),(-2152720621883098,-340634261415794)]),((768,26182,7,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-9539993825633371),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,26185,0,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10225422953944712,-9687242798473938),(-17848010206499015,-17678029156913310),(-12436972836752254,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,26185,1,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9025901082697595),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((768,26185,3,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-18155124108334295),(-9974506882289601,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10320366760425025),(-4562103908545831,-2719696793371279),(-5998634735798737,-4305441243766195)]),((768,26185,5,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9025901082697595),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]),((768,26185,7,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-18155124108334295),(-9974506882289601,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10320366039849085),(-2719696793371279,-954714842414539),(-5257660731699201,-4305441243766195)]),((768,26185,9,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9025901082697595),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,26185,10,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9025900362121655),(-5439393586742557,-2719696793371279),(-2152720621883098,-472999017631885)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L26181S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26181S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26181S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L26182S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26182S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26182S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L26182S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26182S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26182S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L26182S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26182S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26182S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L26182S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26182S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26182S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L26182S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26182S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26182S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L26182S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26182S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26182S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L26182S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26182S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26182S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L26182S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26182S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26182S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L26185S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26185S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26185S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L26185S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26185S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26185S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L26185S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26185S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26185S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L26185S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26185S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26185S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L26185S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26185S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26185S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L26185S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26185S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26185S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L26185S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26185S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26185S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0058
