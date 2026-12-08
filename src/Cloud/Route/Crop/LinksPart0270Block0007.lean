import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0007
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,7611,1,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12757584454512730),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]),((270,7611,2,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12757584454512730),(-2719696793371279,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]),((270,7687,0,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-14958332363542032,-13598483966856393),(8341792409797000,8610882487532388),(-5439393586742557,-2719696793371279),(695968992591267,2152720621883097)]),((270,7688,0,0),[(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(6458161865649291,7534522176590839),(-14278408165199213,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(817140322149506,2152720621883097)]),((270,7691,0,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,6996342021120065),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-4079545190056918,-2719696793371279),(2899382852455987,4305441243766194)]),((270,7691,1,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,6996342021120065),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-5439393586742557,-4079545190056918),(2875997280886917,4305441243766194)]),((270,7691,2,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(6458161865649291,7470117099039740),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,7691,3,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(6458161865649291,7470115657887860),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,7691,4,0),[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(6458161865649291,7318812724806720),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,7693,0,0),[(4126638688683256,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-14958332363542032,-13598483966856393),(8341792409797000,8610882487532388),(-4079545190056918,-2719696793371279),(2499256400250598,4305441243766194)]),((270,7693,1,0),[(4126638688683256,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-14958332363542032,-13598483966856393),(8341792409797000,8610882487532388),(-5439393586742557,-4079545190056918),(2420318026557988,4305441243766194)]),((270,7697,3,0),[(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-12238635570170754,-10878787173485114),(7534522176590839,8072702332061613),(-2719696793371279,0),(3052359683446,2152720621883097)]),((270,7701,0,0),[(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8341792409797000,8610882487532388),(-5439393586742557,-2719696793371279),(572300146823673,2152720621883097)]),((270,7784,0,0),[(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2558355156576745,4305441243766194)]),((270,7784,1,0),[(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-14958332363542032),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2219989268221264,4305441243766194)]),((270,7785,0,0),[(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6996342021120065,7534522176590839),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2156594438138576,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L7611S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7611S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7611S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L7611S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7611S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7611S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L7687S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7687S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7687S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L7688S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7688S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7688S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L7691S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7691S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7691S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L7691S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7691S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7691S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L7691S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7691S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7691S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L7691S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7691S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7691S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L7691S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7691S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7691S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L7693S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7693S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7693S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L7693S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7693S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7693S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L7697S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7697S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7697S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L7701S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7701S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7701S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L7784S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7784S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7784S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L7784S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7784S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7784S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L7785S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7785S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7785S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0007
