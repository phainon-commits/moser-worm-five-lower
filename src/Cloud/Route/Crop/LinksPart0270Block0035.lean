import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0035
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0035
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8560,7,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-12238635570170754,-11176808735514698),(9687242798473936,10093239062289656),(-12025056321010379,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(1449479576901522,2152720621883097)]),((270,8560,8,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2298677602062562,4305441243766194)]),((270,8560,9,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2786483734693302,4305441243766194)]),((270,8560,11,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(131881249760096,2152720621883097)]),((270,8560,12,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(106625063049802,2152720621883097)]),((270,8560,13,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(820213578535224,2152720621883097)]),((270,8560,14,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(769844599726772,2152720621883097)]),((270,8560,19,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4115405912737788)]),((270,8560,20,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3698662979347253)]),((270,8561,0,0),[(0,1179039625338073),(121146321503487039,122030601222490594),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(10629058070547791,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4202720261161367)]),((270,8563,3,0),[(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(1222379981227826,2152720621883097)]),((270,8563,7,0),[(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(394358241802652,2152720621883097)]),((270,8563,8,0),[(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(374200850446482,2152720621883097)]),((270,8563,13,0),[(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4103015609442967)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8560S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8560S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8560S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8560S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8560S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8560S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8560S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8560S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8560S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8560S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8560S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8560S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8560S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8560S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8560S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8560S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8560S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8560S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8560S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8560S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8560S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8560S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8560S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8560S15O0.localLedger at h
  simp at h
theorem linksP270L8560S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8560S19O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8560S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8560S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8560S20O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8560S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8561S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8561S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8561S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8561S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8561S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8561S1O0.localLedger at h
  simp at h
theorem linksP270L8563S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8563S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8563S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8563S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8563S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8563S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8563S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8563S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8563S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8563S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8563S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8563S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0035
