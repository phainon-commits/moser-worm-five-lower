import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0288
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0288
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,35836,6,0),[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-188078967350276)]),((768,35836,9,0),[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-169377139393672)]),((768,35838,4,0),[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-9687242798473938,-8744552927352446),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,35838,6,0),[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-8072702332061615),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-393092910451346)]),((768,35838,8,0),[(73100456770960552,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-8072702332061615),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-378664097821192)]),((768,35849,39,0),[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-201660382674545)]),((768,35849,41,0),[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-160610612503018)]),((768,35849,43,0),[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-614211005243953)]),((768,35849,44,0),[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-581759147193032)]),((768,35868,8,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-9518938776799475,-8159090380113836),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3609431898922266,-2152720621883098)]),((768,35869,8,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-8839014578456656,-8499052479285246),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3876769896258621,-2152720621883098)]),((768,35873,7,0),[(70742377520284405,71921417145622478),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-9149062643003164,-8879972565267777),(-2719696793371279,-2039772595028460),(-1076360310941549,-288813322087478)]),((768,35873,8,0),[(70742377520284405,71921417145622478),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-9149062643003164,-8879972565267777),(-2039772595028460,-1359848396685640),(-1076360310941549,-289148389899754)]),((768,35873,13,0),[(70742377520284405,71921417145622478),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-9149062643003164,-8879972565267777),(-1359848396685640,-679924198342820),(-1076360310941549,-319136598810519)]),((768,35873,14,0),[(70742377520284405,71921417145622478),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-9149062643003164,-8879972565267777),(-1359848396685640,-679924198342820),(-1076360310941549,-289478413680448)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L35836S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35836S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35836S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L35836S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35836S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35836S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L35838S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35838S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35838S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L35838S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35838S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35838S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L35838S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35838S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35838S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L35849S39O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35849S39O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35849S39O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L35849S41O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35849S41O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35849S41O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L35849S43O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35849S43O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35849S43O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L35849S44O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35849S44O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35849S44O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L35868S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35868S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35868S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L35869S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35869S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35869S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L35873S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35873S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35873S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L35873S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35873S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35873S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L35873S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35873S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35873S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L35873S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35873S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35873S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L35874S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35874S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35874S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0288
