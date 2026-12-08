import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0289
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0289
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,35874,3,0),[(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7161548466970823,-7023866580890673),(-10702257597307236,-10198862975142295),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,-602921741986031)]),((768,35874,4,0),[(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-2719696793371279,-2039772595028460),(-1076360310941549,-153704612690423)]),((768,35874,5,0),[(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,-144473314318224)]),((768,35874,6,0),[(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7501438373440206,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-1359848396685640,-679924198342820),(-1076360310941549,-381874984211522)]),((768,35874,7,0),[(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-1359848396685640,-679924198342820),(-1076360310941549,-134504146183077)]),((768,35874,8,0),[(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-679924198342820,0),(-1076360310941549,-124422568201230)]),((768,35874,16,0),[(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7531211850720738,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-2719696793371279,-2039772595028460),(-1076360310941549,-474042411593554)]),((768,35874,17,0),[(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,-474131763010162)]),((768,35874,21,0),[(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-1359848396685640,-679924198342820),(-1076360310941549,-473797415773826)]),((768,35875,2,0),[(71331897332953441,71921417145622478),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,-160191237305717)]),((768,35875,6,0),[(71331897332953441,71921417145622478),(343542670832881130,343984810692382908),(5305678314021330,7074237752028440),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-2152720621883098,-1114728097462983)]),((768,35876,0,0),[(70742377520284405,71921417145622478),(343763740762632019,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-9518938776799475,-8839014578456656),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,-155841840929588)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L35874S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35874S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35874S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L35874S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35874S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35874S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L35874S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35874S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35874S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L35874S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35874S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35874S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L35874S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35874S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35874S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L35874S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35874S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35874S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L35874S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35874S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35874S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L35874S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35874S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35874S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L35874S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35874S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35874S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L35875S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35875S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35875S0O0.localLedger at h
  simp at h
theorem linksP768L35875S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35875S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35875S1O0.localLedger at h
  simp at h
theorem linksP768L35875S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35875S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35875S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L35875S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35875S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35875S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L35875S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35875S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35875S9O0.localLedger at h
  simp at h
theorem linksP768L35875S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35875S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35875S10O0.localLedger at h
  simp at h
theorem linksP768L35876S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35876S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35876S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0289
