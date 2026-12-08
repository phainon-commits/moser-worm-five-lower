import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0022
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0022
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8053,0,0),[(4716158501352293,5305678314021329),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(390085226476203,2152720621883097)]),((270,8054,0,0),[(4716158501352293,5305678314021329),(125567720098504814,127336279536511924),(0,3537118876014220),(-11558711371827934,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2225641465897599,4305441243766194)]),((270,8055,0,0),[(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(653178310947784,4305441243766194)]),((270,8055,1,0),[(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(515541821151878,4305441243766194)]),((270,8055,6,0),[(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,7305375424670528)]),((270,8055,7,0),[(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-768210333493992),(4305441243766194,6826374730031223)]),((270,8058,0,0),[(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(760311380035554,4305441243766194)]),((270,8058,4,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-804388289732614),(4305441243766194,6849559260912926)]),((270,8076,0,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-2719696793371279,0),(260996208485076,4305441243766194)]),((270,8076,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(157148965685436,4305441243766194)]),((270,8076,2,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(47627907931249,4305441243766194)]),((270,8109,0,0),[(0,589519812669036),(119377762065479929,120262041784483484),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2544984149427067,4305441243766194)]),((270,8109,1,0),[(0,589519812669036),(119377762065479929,120262041784483484),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2544909209529267,4305441243766194)]),((270,8109,14,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-16073403275008650,-13598483966856393),(11266179607672119,12657061949101999),(-1359848396685640,0),(6458161865649291,7818442788043144)]),((270,8109,16,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-15857913598886346,-13598483966856393),(11361615567519712,12693056879051765),(-5439393586742557,-3177195862237635),(4305441243766194,5546159162100734)]),((270,8109,17,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-15999356891375276,-13598483966856393),(11297112491640721,12679308290109329),(-2719696793371279,-1359848396685640),(4305441243766194,5624649337558428)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8053S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8053S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8053S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8054S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8054S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8054S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8055S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8055S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8055S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8055S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8055S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8055S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8055S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8055S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8055S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8055S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8055S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8055S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8058S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8058S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8058S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8058S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8058S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8058S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8076S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8076S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8076S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8076S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8076S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8076S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8076S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8076S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8076S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8109S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8109S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8109S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8109S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8109S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8109S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8109S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8109S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8109S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8109S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8109S16O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8109S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L8109S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8109S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8109S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0022
