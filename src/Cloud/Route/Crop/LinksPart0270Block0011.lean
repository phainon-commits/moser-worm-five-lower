import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0011
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,7825,14,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(8821624288783533,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4262844397050674)]),((270,7826,0,0),[(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(59453279688813,2152720621883097)]),((270,7826,1,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(76246301979352,2152720621883097)]),((270,7826,7,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-2719696793371279,0),(143202218359395,2152720621883097)]),((270,7828,15,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9601458232771783,10763603109415485),(-2719696793371279,0),(4305441243766194,5883554434664524)]),((270,7830,0,0),[(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(7534522176590839,8565099254008511),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(947741108463549,2152720621883097)]),((270,7830,4,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8599766883076098),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(691747138156585,2152720621883097)]),((270,7830,7,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8512644928428601),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(779428259733816,2152720621883097)]),((270,7831,0,0),[(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(845709717033664,2152720621883097)]),((270,7831,1,0),[(0,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(633900022238876,2152720621883097)]),((270,7832,0,0),[(0,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(558047154722971,2152720621883097)]),((270,7832,7,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(36043929113711,2152720621883097)]),((270,7834,0,0),[(0,2358079250676146),(122914880941494149,123799160660497704),(0,1768559438007110),(-13598483966856393,-10878787173485114),(8341792409797000,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2453177010015224,4305441243766194)]),((270,7834,1,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(179326131402489,2152720621883097)]),((270,7835,5,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8323890781422189)]),((270,7844,0,0),[(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-14958332363542032),(7803612254326226,8072702332061613),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2432630507651249,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L7825S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7825S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7825S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L7826S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7826S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7826S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L7826S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7826S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7826S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L7826S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7826S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7826S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L7828S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7828S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7828S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L7830S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7830S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7830S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L7830S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7830S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7830S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L7830S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7830S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7830S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L7831S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7831S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7831S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L7831S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7831S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7831S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L7832S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7832S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7832S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L7832S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7832S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7832S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L7834S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7834S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7834S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L7834S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7834S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7834S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L7835S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7835S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7835S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L7844S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7844S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7844S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0011
