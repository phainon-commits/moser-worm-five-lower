import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0234
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0234
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,30579,12,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-8278606186449053,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-158731350450509)]),((768,30579,14,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-8551426325539814,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,30579,15,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-8089970934472804,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-331270377070566)]),((768,30579,22,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-8592325495339801,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((768,30579,24,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-8336866912956539,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-49711813550826)]),((768,30579,30,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-8148231660980290,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-231837382481688)]),((768,30579,31,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-8473977382315968,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((768,30583,38,0),[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8544567163163343,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((768,30583,42,0),[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8100473328803832,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-229940106030670)]),((768,30586,0,0),[(71331897332953441,71921417145622478),(346637649849393573,347521929568397128),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-448670932732800)]),((768,30586,10,0),[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,-29374278209561)]),((768,30595,0,0),[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7803612254326228),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-528613789286298)]),((768,30595,1,0),[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7803612254326228),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-513596986688794)]),((768,30595,2,0),[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-385580185696952)]),((768,30595,3,0),[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-274537271556684)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L30579S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30579S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30579S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L30579S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30579S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30579S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L30579S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30579S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30579S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L30579S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30579S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30579S16O0.localLedger at h
  simp at h
theorem linksP768L30579S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30579S22O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30579S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L30579S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30579S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30579S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L30579S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30579S30O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30579S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L30579S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30579S31O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30579S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L30583S38O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30583S38O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30583S38O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L30583S42O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30583S42O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30583S42O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L30586S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30586S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30586S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L30586S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30586S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30586S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L30595S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30595S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30595S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L30595S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30595S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30595S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L30595S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30595S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30595S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L30595S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L30595S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L30595S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0234
