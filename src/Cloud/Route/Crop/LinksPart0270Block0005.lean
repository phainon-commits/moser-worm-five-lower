import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0005
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,4767,0,0),[(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-22097536446141637,-21757574346970227),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(7193650125114719,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,4767,1,0),[(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-22097536446141637,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-17678029156913310),(7388461433475959,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,4789,0,0),[(11790396253380733,14148475504056880),(123799160660497704,127336279536511924),(10169216768540882,10611356628042660),(-23117422743655867,-21757574346970227),(8610882487532388,9539797828977589),(-19037877553598949,-17678029156913310),(6695704047850962,8610882487532388),(-7479166181771017,-6799241983428197),(807270233206161,1076360310941548)]),((270,4795,1,0),[(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10647654514273116),(-8159090380113836,-6799241983428197),(1076360310941548,2152720621883097)]),((270,5578,2,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-17678029156913310),(9196616331612552,10763603109415485),(-6799241983428197,-6119317785085377),(1076360310941548,2152720621883097)]),((270,5814,0,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(9687242798473936,10750340188656865),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-7479166181771017,-6799241983428197),(2690900777353871,3229080932824645)]),((270,5814,2,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8883283251425848,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]),((270,5814,5,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10192098478429991),(-20660645195810552,-19037877553598949),(10956447245459490,12916323731298582),(-8159090380113836,-6799241983428197),(2401276807333466,3229080932824645)]),((270,5814,6,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9475239268751187,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]),((270,5838,0,0),[(0,4716158501352293),(123799160660497704,124683440379501259),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9149062643003162),(-17678029156913310,-16318180760227671),(8811701958084510,10763603109415485),(-7479166181771017,-6799241983428197),(2152720621883097,3229080932824645)]),((270,5937,0,0),[(0,4716158501352293),(113187804032455044,116724922908469264),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13181891994125366),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]),((270,5937,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13601248456451657),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,5937,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13601248456451657),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,5937,3,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13361037260966821),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,5937,4,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13601248456451657),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,6061,0,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10538846106123964),(-19037877553598949,-16318180760227671),(9338329840079124,12916323731298582),(-10198862975142295,-9518938776799475),(4305441243766194,5381801554707742)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L4767S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4767S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4767S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L4767S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4767S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4767S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L4789S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4789S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4789S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L4795S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4795S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4795S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L5578S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L5578S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L5578S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L5814S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L5814S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L5814S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L5814S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L5814S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L5814S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L5814S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L5814S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L5814S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L5814S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L5814S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L5814S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L5838S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L5838S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L5838S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L5937S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L5937S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L5937S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L5937S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L5937S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L5937S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L5937S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L5937S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L5937S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L5937S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L5937S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L5937S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L5937S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L5937S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L5937S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L6061S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L6061S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L6061S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0005
