import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0082
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0082
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27034,1,0),[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(-8578481790373235,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-5667700867692328,-4305441243766195)]),((768,27034,3,0),[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-8578481790373235,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27034,5,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-22234811792283)]),((768,27034,7,0),[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-8090886065917086,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-2719696793371279,-977072152116687),(-3016560750152645,-2152720621883098)]),((768,27034,8,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4070889451717097,-2152720621883098)]),((768,27034,9,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-91134121483528)]),((768,27034,13,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-488829350466078)]),((768,27034,16,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-620467045558326)]),((768,27035,0,0),[(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19377839652770359,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-6320921692620595,-4305441243766195)]),((768,27035,1,0),[(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19377839652770359,-19037877553598949),(-8156496667016440,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]),((768,27035,6,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4077488486179090,-2152720621883098)]),((768,27035,7,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-9840905617759)]),((768,27042,8,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(-7534522176590841,-6996342021120067),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-486986837786528)]),((768,27042,10,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(-7534522176590841,-6996342021120067),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-614065448903996)]),((768,27048,1,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6116897820861605,-4305441243766195)]),((768,27048,13,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-302430045632825)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27034S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27034S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27034S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27034S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27034S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27034S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27034S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27034S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27034S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27034S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27034S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27034S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27034S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27034S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27034S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27034S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27034S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27034S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27034S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27034S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27034S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27034S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27034S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27034S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27035S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27035S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27035S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27035S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27035S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27035S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27035S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27035S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27035S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27035S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27035S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27035S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27042S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27042S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27042S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27042S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27042S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27042S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27048S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27048S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27048S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27048S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27048S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27048S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0082
