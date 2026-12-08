import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0011
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,9686,0,0),[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8118540329356962,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((768,9879,0,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-11249819651521749,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8984802313362123),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292)]),((768,9879,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-11455690359415930,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]),((768,9879,2,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-11455690359415930,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]),((768,10243,1,0),[(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10575365615358326,-9687242798473938),(-19037877553598949,-16318180760227671),(-8610882487532389,-6804828788837941),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,10243,2,0),[(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6552282053829751),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,10243,4,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10364817649035143,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,10518,2,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12502540203295186,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((768,10518,4,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10521986070270969,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5891218480366397),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((768,10518,5,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10571063776994262,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5744614422992471),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((768,10518,6,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10325139855454098,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-6014555140625476),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((768,10539,0,0),[(58951981266903670,61310060517579817),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-2029408461205991),(-19037877553598949,-16318180760227671),(-11309185741521777,-8610882487532389),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]),((768,10541,0,0),[(63668139768255964,66026219018932111),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-423096972032799),(-19037877553598949,-16318180760227671),(-12791364334021770,-8610882487532389),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]),((768,10541,1,0),[(63668139768255964,66026219018932111),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-1000866290243951),(-21757574346970227,-19037877553598949),(-11478490102745471,-8610882487532389),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]),((768,10541,2,0),[(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-110179664163693),(-21757574346970227,-16318180760227671),(-11448974591651595,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L9686S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L9686S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L9686S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L9879S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L9879S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L9879S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L9879S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L9879S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L9879S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L9879S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L9879S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L9879S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L10243S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10243S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10243S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L10243S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10243S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10243S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L10243S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10243S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10243S3O0.localLedger at h
  simp at h
theorem linksP768L10243S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10243S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10243S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L10518S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10518S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10518S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L10518S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10518S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10518S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L10518S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10518S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10518S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L10518S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10518S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10518S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L10539S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10539S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10539S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L10541S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10541S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10541S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L10541S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10541S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10541S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L10541S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L10541S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L10541S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0011
