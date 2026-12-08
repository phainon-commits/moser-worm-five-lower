import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0033
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0033
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8533,4,0),[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9302074061638942),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((270,8545,0,0),[(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-16998104958570491,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(483744246054821,2152720621883097)]),((270,8552,0,0),[(0,4716158501352293),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-14958332363542032,-14118449043418288),(9687242798473936,9956332876209323),(-14761372117582595,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(1479717825663598,2152720621883097)]),((270,8552,1,0),[(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2183922280677460,4305441243766194)]),((270,8552,2,0),[(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2648481192319683,4305441243766194)]),((270,8552,5,0),[(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(710330791658966,2152720621883097)]),((270,8552,7,0),[(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(332050760813996,2152720621883097)]),((270,8554,0,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-13598483966856393,-12238635570170754),(10494513031680097,10763603109415485),(-4079545190056918,-2719696793371279),(2326606404935722,4305441243766194)]),((270,8554,1,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-13598483966856393,-12238635570170754),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(2317793040608943,4305441243766194)]),((270,8554,5,0),[(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(386470096983320,2152720621883097)]),((270,8554,17,0),[(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(4305441243766194,6074651174053109)]),((270,8555,0,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-4079545190056918,-2719696793371279),(2326677021377880,4305441243766194)]),((270,8555,1,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(2390160482301234,4305441243766194)]),((270,8555,5,0),[(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(313201214789615,2152720621883097)]),((270,8555,6,0),[(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(327232269500680,2152720621883097)]),((270,8555,15,0),[(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(4305441243766194,6050366323710446)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8533S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8533S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8533S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8545S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8545S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8545S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8552S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8552S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8552S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8552S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8552S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8552S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8552S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8552S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8552S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8552S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8552S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8552S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8552S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8552S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8552S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8554S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8554S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8554S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8554S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8554S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8554S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8554S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8554S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8554S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8554S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8554S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8554S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8555S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8555S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8555S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8555S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8555S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8555S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8555S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8555S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8555S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8555S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8555S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8555S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L8555S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8555S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8555S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0033
