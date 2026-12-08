import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0009
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,7805,2,0),[(2358079250676146,4716158501352293),(126451999817508369,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(7265432098855452,7534522176590839),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(3205118900503273,4305441243766194)]),((270,7805,3,0),[(2358079250676146,4716158501352293),(125567720098504814,126451999817508369),(0,3537118876014220),(-14958332363542032,-13598483966856393),(7265432098855452,7534522176590839),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(3197477913231491,4305441243766194)]),((270,7809,0,0),[(3537118876014219,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(6996342021120065,7534522176590839),(-14278408165199213,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,3934459206045386)]),((270,7810,0,0),[(2358079250676146,4716158501352293),(126451999817508369,127336279536511924),(0,3537118876014220),(-12238635570170754,-11558711371827934),(7265432098855452,7534522176590839),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2966894332886062,4305441243766194)]),((270,7810,1,0),[(2358079250676146,4716158501352293),(125567720098504814,126451999817508369),(0,3537118876014220),(-12238635570170754,-11558711371827934),(7265432098855452,7534522176590839),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2963940692106447,4305441243766194)]),((270,7810,2,0),[(2358079250676146,4716158501352293),(126451999817508369,127336279536511924),(0,3537118876014220),(-12238635570170754,-11558711371827934),(6996342021120065,7265432098855452),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2965822836462718,4305441243766194)]),((270,7810,3,0),[(2358079250676146,4716158501352293),(126451999817508369,127336279536511924),(0,3537118876014220),(-12238635570170754,-11558711371827934),(7265432098855452,7534522176590839),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(3030711420469812,4305441243766194)]),((270,7810,4,0),[(2358079250676146,4716158501352293),(125567720098504814,126451999817508369),(0,3537118876014220),(-12238635570170754,-11558711371827934),(7265432098855452,7534522176590839),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(3036236796780640,4305441243766194)]),((270,7810,5,0),[(2358079250676146,4716158501352293),(126451999817508369,127336279536511924),(0,3537118876014220),(-12238635570170754,-11558711371827934),(6996342021120065,7265432098855452),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(3021615590374405,4305441243766194)]),((270,7810,6,0),[(2358079250676146,4716158501352293),(125567720098504814,126451999817508369),(0,3537118876014220),(-12238635570170754,-11558711371827934),(6996342021120065,7265432098855452),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(3027867307233135,4305441243766194)]),((270,7819,0,0),[(0,589519812669036),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(8806327182145221,10763603109415485),(-5439393586742557,-2719696793371279),(950031819378014,2152720621883097)]),((270,7819,12,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8725253021365327,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((270,7819,17,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8729113146677939,10763603109415485),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]),((270,7821,0,0),[(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(59461926600098,2152720621883097)]),((270,7821,1,0),[(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(59470573511382,2152720621883097)]),((270,7822,0,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-16998104958570491,-16318180760227671),(7803612254326226,8072702332061613),(-16318180760227671,-15638256561884852),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2762552687137365,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L7805S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7805S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7805S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L7805S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7805S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7805S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L7809S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7809S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7809S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L7810S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7810S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7810S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L7810S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7810S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7810S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L7810S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7810S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7810S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L7810S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7810S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7810S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L7810S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7810S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7810S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L7810S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7810S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7810S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L7810S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7810S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7810S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L7819S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7819S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7819S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L7819S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7819S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7819S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L7819S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7819S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7819S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L7821S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7821S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7821S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L7821S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7821S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7821S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L7822S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7822S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7822S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0009
