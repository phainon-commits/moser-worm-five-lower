import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0023
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0023
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8112,0,0),[(0,1179039625338073),(119819901924981706,120262041784483484),(0,3537118876014220),(-17678029156913310,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2211550603383482,4305441243766194)]),((270,8112,16,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8494264477341406)]),((270,8112,18,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-15661672667859393,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2992404882903309),(4305441243766194,5673717676794495)]),((270,8112,19,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-15369042455015726,-13598483966856393),(10763603109415485,12683407646634146),(-2719696793371279,-507565766067820),(4305441243766194,5542249317048236)]),((270,8121,0,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(-19377839652770359,-19037877553598949),(8610882487532388,9149062643003162),(-17678029156913310,-16318180760227671),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(2577350258941083,4305441243766194)]),((270,8121,3,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(237354832457173,2152720621883097)]),((270,8122,0,0),[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9149062643003162),(-17678029156913310,-16318180760227671),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(399426052391340,2152720621883097)]),((270,8122,1,0),[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(408473603898742,2152720621883097)]),((270,8122,2,0),[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4206316655679800)]),((270,8122,4,0),[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,5733227881982599)]),((270,8123,0,0),[(2358079250676146,4716158501352293),(125567720098504814,126009859958006591),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9149062643003162),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,3741195694804081)]),((270,8123,1,0),[(2358079250676146,4716158501352293),(125567720098504814,126009859958006591),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9043920525238661),(-19037877553598949,-17678029156913310),(9149479135896701,9687242798473936),(-5439393586742557,-3961871355969294),(2152720621883097,2912519672425042)]),((270,8132,4,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(103234753250318,2152720621883097)]),((270,8132,8,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(405180571851209,2152720621883097)]),((270,8133,1,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2824522938585924,4305441243766194)]),((270,8133,5,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(36794769243587,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8112S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8112S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8112S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8112S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8112S16O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8112S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8112S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8112S18O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8112S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8112S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8112S19O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8112S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8121S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8121S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8121S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8121S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8121S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8121S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8122S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8122S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8122S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8122S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8122S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8122S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8122S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8122S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8122S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8122S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8122S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8122S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8123S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8123S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8123S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8123S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8123S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8123S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8132S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8132S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8132S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8132S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8132S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8132S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8133S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8133S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8133S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L8133S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8133S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8133S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0023
