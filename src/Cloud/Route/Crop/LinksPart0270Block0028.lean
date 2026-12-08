import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0028
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0028
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8439,0,0),[(0,1179039625338073),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(9956332876209323,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2668629936764568,4305441243766194)]),((270,8444,0,0),[(4716158501352293,5895198126690366),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9418152720738549,9687242798473936),(-17678029156913310,-16318180760227671),(10763603109415485,11032693187150872),(-5439393586742557,-2719696793371279),(2152720621883097,3972484718995141)]),((270,8459,2,0),[(0,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-18985445205585220),(11839963420357033,11857633383567015),(-19600889836839103,-19037877553598949),(10763603109415485,12407189271408557),(-5439393586742557,-2719696793371279),(4305441243766194,5965848530511480)]),((270,8459,15,0),[(0,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(11839963420357033,12406976701506145),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8082578545900453)]),((270,8459,18,0),[(0,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(11839963420357033,12595093138805321),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]),((270,8459,21,0),[(0,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-18265089761443697,-16318180760227671),(11839963420357033,12064084875669142),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((270,8469,2,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4096952683480616)]),((270,8471,0,0),[(0,589519812669036),(119377762065479929,120262041784483484),(0,3537118876014220),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(3106220573262157,4305441243766194)]),((270,8471,1,0),[(0,589519812669036),(119377762065479929,120262041784483484),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2694740005964212,4305441243766194)]),((270,8471,5,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(189239094614287,2152720621883097)]),((270,8472,0,0),[(0,589519812669036),(119377762065479929,120262041784483484),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2707889075724253,4305441243766194)]),((270,8472,1,0),[(0,589519812669036),(119377762065479929,120262041784483484),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2285713720319198,4305441243766194)]),((270,8475,0,0),[(0,1179039625338073),(119819901924981706,120262041784483484),(0,3537118876014220),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-15498815299574273,-13598483966856393),(10843045886266360,11839963420357033),(-5439393586742557,-2719696793371279),(3307654695091423,4305441243766194)]),((270,8475,1,0),[(0,1179039625338073),(119819901924981706,120262041784483484),(0,3537118876014220),(-16318180760227671,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2744219073486295,4305441243766194)]),((270,8475,5,0),[(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4095941715436263)]),((270,8476,0,0),[(0,2358079250676146),(119819901924981706,120262041784483484),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(10225422953944710,10494513031680097),(-15550678752883071,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8439S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8439S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8439S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8444S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8444S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8444S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8459S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8459S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8459S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8459S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8459S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8459S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8459S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8459S18O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8459S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8459S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8459S21O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8459S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8469S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8469S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8469S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8471S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8471S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8471S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8471S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8471S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8471S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8471S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8471S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8471S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8472S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8472S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8472S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8472S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8472S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8472S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8475S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8475S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8475S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8475S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8475S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8475S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8475S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8475S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8475S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L8476S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8476S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8476S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0028
