import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0004
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,3619,0,0),[(2358079250676146,4716158501352293),(113187804032455044,116724922908469264),(0,3537118876014220),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,12805904835922683),(-4079545190056918,-3399620991714099),(3229080932824645,4305441243766194)]),((270,4175,2,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12361768487582690),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((270,4175,3,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,11796961609963020),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((270,4448,0,0),[(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12878689491084454),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]),((270,4448,1,0),[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17076052990705041),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]),((270,4462,0,0),[(7074237752028440,8253277377366513),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11655256748407733),(-19037877553598949,-16318180760227671),(9204980777128475,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)]),((270,4462,1,0),[(7074237752028440,8253277377366513),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11923612198971904),(-19037877553598949,-16318180760227671),(8781764910065513,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)]),((270,4492,0,0),[(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,9642273815762688),(-19037877553598949,-16318180760227671),(6532624021600264,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((270,4492,1,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,10199611203184386),(-16318180760227671,-10878787173485114),(5012037290326175,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((270,4492,2,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,9517395843567137),(-21757574346970227,-16318180760227671),(6326932737115238,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((270,4492,3,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,9335459786108594),(-16318180760227671,-10878787173485114),(6503135892392123,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((270,4761,0,0),[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,9937262473659217),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-6799241983428197),(300222921527444,4305441243766194)]),((270,4761,1,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,9038424692541388),(-19037877553598949,-16318180760227671),(7179968549734738,8610882487532388),(-8159090380113836,-6799241983428197),(1230256596832112,4305441243766194)]),((270,4761,7,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12422471966528061),(-8159090380113836,-6799241983428197),(266794683077308,4305441243766194)]),((270,4761,8,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,7074237752028440),(-23117422743655867,-21757574346970227),(9339054018899205,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10399782155390167),(-8159090380113836,-6799241983428197),(1943270813293051,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L3619S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L3619S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L3619S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L4175S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4175S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4175S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L4175S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4175S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4175S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L4448S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4448S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4448S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L4448S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4448S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4448S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L4462S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4462S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4462S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L4462S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4462S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4462S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L4492S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4492S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4492S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L4492S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4492S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4492S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L4492S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4492S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4492S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L4492S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4492S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4492S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L4761S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4761S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4761S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L4761S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4761S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4761S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L4761S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4761S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4761S6O0.localLedger at h
  simp at h
theorem linksP270L4761S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4761S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4761S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L4761S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L4761S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L4761S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0004
