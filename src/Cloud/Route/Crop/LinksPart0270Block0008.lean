import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0008
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,7788,1,0),[(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(0,3537118876014220),(-16318180760227671,-14958332363542032),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2207542039427152,4305441243766194)]),((270,7788,2,0),[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-16318180760227671,-14958332363542032),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(168209806370258,2152720621883097)]),((270,7790,0,0),[(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(0,3537118876014220),(-14958332363542032,-14278408165199213),(6996342021120065,7534522176590839),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2669870047957961,4305441243766194)]),((270,7791,0,0),[(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(0,3537118876014220),(-14278408165199213,-13598483966856393),(6996342021120065,7534522176590839),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2846592017911920,4305441243766194)]),((270,7793,0,0),[(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(0,3537118876014220),(-13598483966856393,-12918559768513574),(6996342021120065,7534522176590839),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2425711537471727,4305441243766194)]),((270,7793,1,0),[(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(0,3537118876014220),(-13598483966856393,-12918559768513574),(6996342021120065,7534522176590839),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2458677166168139,4305441243766194)]),((270,7794,0,0),[(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(6996342021120065,7534522176590839),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2389060883416216,4305441243766194)]),((270,7794,1,0),[(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(6996342021120065,7534522176590839),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2637737405048628,4305441243766194)]),((270,7795,1,0),[(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(0,3537118876014220),(-12238635570170754,-11558711371827934),(6996342021120065,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2240156027064659,4305441243766194)]),((270,7795,2,0),[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-12238635570170754,-11558711371827934),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(304019636157302,2152720621883097)]),((270,7802,0,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(6996342021120065,7534522176590839),(-16998104958570491,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,3944129335165276)]),((270,7803,0,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-15638256561884852,-14958332363542032),(7265432098855452,7534522176590839),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2529958699918278,4305441243766194)]),((270,7803,1,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-15638256561884852),(7265432098855452,7534522176590839),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2552140189090973,4305441243766194)]),((270,7803,2,0),[(2358079250676146,4716158501352293),(125567720098504814,126451999817508369),(0,3537118876014220),(-16318180760227671,-14958332363542032),(7265432098855452,7534522176590839),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2842301708762902,4305441243766194)]),((270,7805,0,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-14278408165199213,-13598483966856393),(7265432098855452,7534522176590839),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2876328025243552,4305441243766194)]),((270,7805,1,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-14958332363542032,-14278408165199213),(7265432098855452,7534522176590839),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2702474668108243,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L7788S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7788S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7788S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L7788S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7788S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7788S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L7790S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7790S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7790S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L7791S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7791S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7791S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L7793S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7793S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7793S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L7793S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7793S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7793S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L7794S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7794S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7794S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L7794S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7794S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7794S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L7795S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7795S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7795S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L7795S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7795S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7795S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L7802S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7802S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7802S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L7803S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7803S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7803S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L7803S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7803S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7803S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L7803S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7803S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7803S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L7805S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7805S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7805S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L7805S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7805S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7805S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0008
