import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0012
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,7844,1,0),[(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-14958332363542032),(7803612254326226,8072702332061613),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2998065727490929,4305441243766194)]),((270,7844,2,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2190913308451020,4305441243766194)]),((270,7844,12,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4030948647917814)]),((270,7844,13,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,4243161144663273)]),((270,7844,18,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-1359848396685640,0),(4305441243766194,6445690137273207)]),((270,7846,0,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-15638256561884852),(8072702332061613,8341792409797000),(-16318180760227671,-14958332363542032),(9552697759606242,9687242798473936),(-5439393586742557,-4079545190056918),(3396411636547641,4305441243766194)]),((270,7846,1,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(3193350454244998,4305441243766194)]),((270,7846,2,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2541173023278401,4305441243766194)]),((270,7846,3,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2581921592706849,4305441243766194)]),((270,7846,5,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(421174475423867,2152720621883097)]),((270,7846,7,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(631391697390416,2152720621883097)]),((270,7846,8,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(79333249307937,2152720621883097)]),((270,7846,9,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(38886601198508,2152720621883097)]),((270,7846,10,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4193621548762198)]),((270,7846,11,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3448303912894055)]),((270,7846,13,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4132572913941384)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L7844S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7844S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7844S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L7844S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7844S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7844S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L7844S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7844S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7844S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L7844S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7844S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7844S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L7844S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7844S18O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7844S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L7846S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7846S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7846S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L7846S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7846S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7846S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L7846S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7846S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7846S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L7846S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7846S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7846S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L7846S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7846S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7846S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L7846S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7846S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7846S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L7846S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7846S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7846S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L7846S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7846S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7846S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L7846S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7846S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7846S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L7846S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7846S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7846S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L7846S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7846S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7846S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0012
