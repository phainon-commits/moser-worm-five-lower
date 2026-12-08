import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0019
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,7943,3,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(308690409402841,2152720621883097)]),((270,7943,4,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(671996872206729,2152720621883097)]),((270,7943,5,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,4050716928266179)]),((270,7943,7,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,4037495080336160)]),((270,7943,8,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(355559550868870,2152720621883097)]),((270,7944,1,0),[(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3898053547809604)]),((270,7944,3,0),[(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3851580002534842)]),((270,7946,2,0),[(0,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(182539179520640,2152720621883097)]),((270,7946,3,0),[(0,2358079250676146),(125567720098504814,126451999817508369),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(594547928982883,2152720621883097)]),((270,7946,6,0),[(0,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(220510649274867,2152720621883097)]),((270,7961,0,0),[(589519812669036,1179039625338073),(125567720098504814,126451999817508369),(0,3537118876014220),(-11558711371827934,-10878787173485114),(8341792409797000,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(4305441243766194,5790327040074193)]),((270,7971,4,0),[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-14958332363542032,-14278408165199213),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(4305441243766194,6406268868726938)]),((270,7981,0,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(7534522176590839,8072702332061613),(-16658142859399081,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(355318157928843,2152720621883097)]),((270,7981,1,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(7534522176590839,8072702332061613),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4269735985344461)]),((270,7983,0,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8341792409797000),(-16998104958570491,-16318180760227671),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,3384918450298592)]),((270,7983,1,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-17678029156913310,-16318180760227671),(8823762958174579,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L7943S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7943S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7943S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L7943S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7943S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7943S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L7943S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7943S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7943S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L7943S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7943S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7943S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L7943S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7943S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7943S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L7944S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7944S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7944S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L7944S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7944S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7944S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L7946S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7946S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7946S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L7946S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7946S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7946S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L7946S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7946S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7946S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L7961S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7961S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7961S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L7971S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7971S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7971S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L7981S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7981S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7981S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L7981S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7981S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7981S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L7983S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7983S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7983S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L7983S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7983S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7983S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0019
