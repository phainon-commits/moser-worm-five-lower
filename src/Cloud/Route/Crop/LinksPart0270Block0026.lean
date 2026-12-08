import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0026
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0026
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8279,1,0),[(2358079250676146,2947599063345182),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2283512360821340,4305441243766194)]),((270,8282,0,0),[(2652839157010664,2947599063345182),(123799160660497704,124683440379501259),(5305678314021330,7074237752028440),(-18357953355256130,-17678029156913310),(9418152720738549,9687242798473936),(-14958332363542032,-14278408165199213),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2808607577790767,3229080932824645)]),((270,8282,1,0),[(2358079250676146,2652839157010664),(123799160660497704,124683440379501259),(5305678314021330,7074237752028440),(-18357953355256130,-17678029156913310),(9418152720738549,9687242798473936),(-14958332363542032,-14278408165199213),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2750145090019974,3229080932824645)]),((270,8283,0,0),[(2358079250676146,2652839157010664),(123799160660497704,124683440379501259),(5305678314021330,7074237752028440),(-18357953355256130,-17678029156913310),(9418152720738549,9687242798473936),(-14278408165199213,-13598483966856393),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2750140045988392,3229080932824645)]),((270,8288,0,0),[(2358079250676146,2947599063345182),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2267519177824621,3229080932824645)]),((270,8289,1,0),[(2358079250676146,2947599063345182),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2267502604577993,3229080932824645)]),((270,8290,0,0),[(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2218962447506223,4305441243766194)]),((270,8308,0,0),[(2358079250676146,2947599063345182),(121146321503487039,122030601222490594),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2887360763466699,4305441243766194)]),((270,8308,1,0),[(2358079250676146,2947599063345182),(121146321503487039,122030601222490594),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10225422953944710,10763603109415485),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2887334102156905,4305441243766194)]),((270,8308,2,0),[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-17678029156913310,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2278256479912213,4305441243766194)]),((270,8308,13,0),[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-1359848396685640,0),(4305441243766194,6018872111084289)]),((270,8308,15,0),[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6318803919931820)]),((270,8309,0,0),[(2358079250676146,2947599063345182),(121146321503487039,122030601222490594),(0,3537118876014220),(-17678029156913310,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2848344458598922,4305441243766194)]),((270,8309,1,0),[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2455278930033310,4305441243766194)]),((270,8317,0,0),[(2358079250676146,2947599063345182),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2258953691621333,4305441243766194)]),((270,8326,9,0),[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(9687242798473936,10225422953944710),(-16268262861957896,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2771431623874719),(4305441243766194,5800474190466614)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8279S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8279S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8279S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8282S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8282S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8282S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8282S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8282S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8282S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8283S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8283S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8283S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8288S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8288S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8288S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8289S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8289S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8289S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8290S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8290S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8290S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8308S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8308S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8308S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8308S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8308S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8308S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8308S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8308S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8308S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8308S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8308S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8308S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8308S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8308S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8308S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8309S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8309S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8309S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8309S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8309S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8309S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8317S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8317S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8317S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L8326S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8326S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8326S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0026
