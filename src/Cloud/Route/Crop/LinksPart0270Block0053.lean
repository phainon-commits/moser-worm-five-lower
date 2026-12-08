import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0053
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0053
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,14545,2,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,7772819522378030),(-10878787173485114,-5439393586742557),(4838607631843809,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]),((270,14580,0,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,18569874099074655),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(5721990500192383,8610882487532388),(-6799241983428197,-6119317785085377),(0,2152720621883097)]),((270,14580,1,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,7585945358000067),(-8159090380113836,-5439393586742557),(5273639503177110,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((270,14580,3,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(4846898578613813,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((270,14580,4,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,7333948422434387),(-5439393586742557,-2719696793371279),(6209661885122271,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((270,14580,5,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4955048380353458,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,11824623799738240),(-6799241983428197,-5439393586742557),(62129498731382,2152720621883097)]),((270,14580,7,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4929411008970704,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,11899793561262666),(-6799241983428197,-5439393586742557),(36491406772687,2152720621883097)]),((270,14935,0,0),[(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(0,3537118876014220),(-16318180760227671,-14958332363542032),(6458161865649291,7534522176590839),(-19037877553598949,-16318180760227671),(7012075796778247,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]),((270,14935,1,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-16318180760227671,-14958332363542032),(6458161865649291,8478488187702742),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((270,15232,1,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8282279682593107),(-10878787173485114,-8159090380113836),(5681208784270677,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]),((270,15232,3,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12031320287660096),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]),((270,15598,0,0),[(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(2209896161024371,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8839014578456656,-8159090380113836),(0,1076360310941548)]),((270,15650,1,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8427334501695217),(-21757574346970227,-19037877553598949),(6509764470467672,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((270,15650,2,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(5292922835917600,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L14545S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L14545S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L14545S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L14580S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L14580S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L14580S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L14580S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L14580S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L14580S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L14580S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L14580S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L14580S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L14580S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L14580S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L14580S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L14580S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L14580S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L14580S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L14580S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L14580S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L14580S6O0.localLedger at h
  simp at h
theorem linksP270L14580S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L14580S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L14580S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L14580S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L14580S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L14580S8O0.localLedger at h
  simp at h
theorem linksP270L14935S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L14935S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L14935S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L14935S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L14935S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L14935S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L15232S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15232S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15232S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L15232S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15232S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15232S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L15598S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15598S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15598S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L15650S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15650S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15650S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L15650S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15650S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15650S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0053
