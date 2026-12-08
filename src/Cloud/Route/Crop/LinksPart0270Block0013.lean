import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0013
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,7846,14,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,3379118534554479)]),((270,7848,0,0),[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-4079545190056918,-2719696793371279),(3533784395549368,4305441243766194)]),((270,7848,1,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2544956046965392,4305441243766194)]),((270,7848,4,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(418322435851846,2152720621883097)]),((270,7848,6,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(590607099164949,2152720621883097)]),((270,7848,7,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(28075800364997,2152720621883097)]),((270,7848,8,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4269121334067317)]),((270,7849,1,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(4305441243766194,6436558278380781)]),((270,7853,0,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-13598483966856393,-12918559768513574),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2442748114430114,4305441243766194)]),((270,7853,8,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6382224690748362)]),((270,7857,7,0),[(0,1179039625338073),(124683440379501259,125567720098504814),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-13598483966856393,-12918559768513574),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,3224928974256181)]),((270,7857,8,0),[(0,1179039625338073),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-13598483966856393,-12918559768513574),(9149062643003162,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,3152845439484399)]),((270,7858,0,0),[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,8842797190035550),(-15638256561884852,-14958332363542032),(8072702332061613,8341792409797000),(-13598483966856393,-12918559768513574),(9552697759606242,9687242798473936),(-5439393586742557,-4079545190056918),(1175842304694371,2152720621883097)]),((270,7859,0,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,8842797190035550),(-15638256561884852,-14958332363542032),(8072702332061613,8341792409797000),(-12918559768513574,-12238635570170754),(9552697759606242,9687242798473936),(-5439393586742557,-4079545190056918),(1097648285948173,2152720621883097)]),((270,7867,0,0),[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-14958332363542032,-14278408165199213),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-4079545190056918,-2719696793371279),(2696687722731057,4305441243766194)]),((270,7867,3,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4132638486351959)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L7846S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7846S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7846S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L7848S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7848S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7848S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L7848S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7848S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7848S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L7848S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7848S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7848S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L7848S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7848S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7848S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L7848S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7848S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7848S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L7848S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7848S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7848S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L7849S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7849S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7849S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L7853S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7853S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7853S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L7853S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7853S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7853S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L7857S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7857S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7857S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L7857S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7857S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7857S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L7858S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7858S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7858S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L7859S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7859S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7859S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L7867S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7867S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7867S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L7867S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7867S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7867S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0013
