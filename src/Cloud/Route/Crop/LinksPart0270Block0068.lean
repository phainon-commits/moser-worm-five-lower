import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0068
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0068
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,21906,12,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6645453243496734),(-16318180760227671,-10878787173485114),(179539421880841,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((270,21906,16,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12250122451380324),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((270,21906,17,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10743702243094091),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((270,21906,18,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-11798136148745837),(12916323731298582,14336865699010414),(-21253906896739859,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((270,21906,19,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-15415655071446980),(12916323731298582,13261950863405266),(-17571381936153340,-16318180760227671),(12916323731298582,14921165596969223),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((270,21915,3,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(5250662498166236,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,21915,6,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(5860640119760462,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,21915,7,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(5282228768386432,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,21969,6,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(5045245753114494,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((270,21971,3,0),[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,11785495805599705),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,21971,4,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12412446593469564),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,22231,1,0),[(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,12878350099816535),(-13598483966856393,-10878787173485114),(8709326851931065,10763603109415485),(-4079545190056918,-3399620991714099),(1076360310941548,2152720621883097)]),((270,22318,0,0),[(11790396253380733,12969435878718806),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(0,2029750734777672),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-4079545190056918,-3739583090885509),(0,2152720621883097)]),((270,22325,1,0),[(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(3229080932824645,4305441243766194),(-13598483966856393,-10878787173485114),(2529769909021899,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((270,22727,0,0),[(10611356628042660,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,11053496487544437),(-14958332363542032,-13598483966856393),(10763603109415485,11032693187150872),(-13598483966856393,-12238635570170754),(9308150678544159,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((270,23964,6,0),[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-13598483966856393,-12570568336674512),(12916323731298582,13283214338829918),(-14803186418826864,-13598483966856393),(10763603109415485,12795139431373417),(-5439393586742557,-3010118801245653),(2152720621883097,4118833692486173)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L21906S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21906S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21906S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L21906S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21906S16O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21906S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L21906S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21906S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21906S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L21906S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21906S18O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21906S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L21906S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21906S19O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21906S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L21915S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21915S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21915S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L21915S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21915S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21915S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L21915S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21915S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21915S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L21969S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21969S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21969S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L21971S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21971S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21971S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L21971S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21971S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21971S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L22231S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L22231S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L22231S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L22318S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L22318S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L22318S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L22325S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L22325S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L22325S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L22727S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L22727S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L22727S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L23964S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L23964S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L23964S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0068
