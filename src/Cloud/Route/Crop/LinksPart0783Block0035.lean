import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0035
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0035
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,3962,5,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(12916323731298582,13771895971228218),(-13598483966856393,-10878787173485114),(9447289569175756,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3962,7,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(12916323731298582,14305742582993552),(-13598483966856393,-10878787173485114),(12916323731298582,16453448716907549),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3962,8,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(12916323731298582,14645276524948387),(-16318180760227671,-13598483966856393),(12916323731298582,15526951628318262),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3962,9,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(12916323731298582,14305742582993552),(-13598483966856393,-10878787173485114),(12916323731298582,15551542002859646),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3978,0,0),[(11790396253380733,12969435878718806),(435065621749749076,438602740625763297),(9727076909039105,10611356628042660),(-14958332363542032,-13598483966856393),(8632425546421907,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,13963816328916657),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3978,3,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14056351250028283),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3978,5,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16231860086025875),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3978,7,0),[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,12634113767128740),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3979,0,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(12916323731298582,13454503886769356),(-16318180760227671,-13598483966856393),(15069044353181679,16559133428355157),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3979,1,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(12916323731298582,14215537283897172),(-13598483966856393,-10878787173485114),(12916323731298582,16514662363618710),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3979,2,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(12916323731298582,13681690672131838),(-13598483966856393,-10878787173485114),(9609761429332774,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3979,3,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(12916323731298582,14753715998216065),(-16318180760227671,-13598483966856393),(12916323731298582,16601367825372668),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3979,4,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(12916323731298582,14215537283897172),(-13598483966856393,-10878787173485114),(12916323731298582,16927363586559657),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3979,5,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(12916323731298582,13951382791065412),(-15686078574960040,-13598483966856393),(12916323731298582,14821971113016612),(-6799241983428197,-5439393586742557),(2220320733153838,4305441243766194)]),((783,3979,6,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(12916323731298582,14215537283897172),(-13598483966856393,-10878787173485114),(12916323731298582,15824803855001859),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,4007,0,0),[(11790396253380733,12969435878718806),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-13598483966856393,-12656603662803917),(12916323731298582,13496417627493399),(-14708371595439878,-13598483966856393),(15069044353181679,15951262770810601),(-6119317785085377,-5439393586742557),(3229080932824645,3767261088295419)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L3962S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3962S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3962S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L3962S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3962S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3962S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L3962S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3962S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3962S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L3962S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3962S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3962S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L3978S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3978S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3978S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L3978S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3978S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3978S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L3978S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3978S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3978S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L3978S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3978S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3978S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L3979S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3979S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3979S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L3979S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3979S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3979S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L3979S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3979S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3979S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L3979S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3979S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3979S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L3979S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3979S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3979S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L3979S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3979S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3979S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L3979S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3979S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3979S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L4007S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4007S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4007S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0035
