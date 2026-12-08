import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0232
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0232
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,30535,1,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-12238635570170754,-11558711371827934),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-806231522988104)]),((768,30535,3,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-12238635570170754,-11558711371827934),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-554300159832999)]),((768,30535,4,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-12238635570170754,-11558711371827934),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-598591080584351)]),((768,30535,5,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-12238635570170754,-11558711371827934),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-642881280759764)]),((768,30548,10,0),[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-30866590982086)]),((768,30548,13,0),[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-173258881984495)]),((768,30549,7,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-57590590882933)]),((768,30549,11,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4110237942093388,-2152720621883098)]),((768,30549,19,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2574252502973392)]),((768,30549,20,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-398306997955931)]),((768,30549,25,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-505399714791040)]),((768,30550,8,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3908085406051564,-2152720621883098)]),((768,30551,11,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3993442670221072,-2152720621883098)]),((768,30551,13,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3931914131823966,-2152720621883098)]),((768,30552,10,0),[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8024031030168696,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-459491821629476)]),((768,30552,25,0),[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8772331850430008),(-1359848396685640,0),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L30535S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30535S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30535S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L30535S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30535S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30535S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L30535S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30535S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30535S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L30535S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30535S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30535S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L30548S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30548S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30548S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L30548S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30548S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30548S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L30549S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30549S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30549S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L30549S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30549S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30549S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L30549S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30549S19O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30549S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L30549S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30549S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30549S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L30549S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30549S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30549S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L30550S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30550S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30550S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L30551S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30551S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30551S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L30551S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30551S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30551S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L30552S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30552S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30552S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L30552S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30552S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30552S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0232
