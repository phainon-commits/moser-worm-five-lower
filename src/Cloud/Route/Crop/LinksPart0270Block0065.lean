import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0065
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0065
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,20211,6,0),[(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17028179366378122),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((270,20211,7,0),[(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,11041230210604517),(-10878787173485114,-5439393586742557),(4331413682961224,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((270,20211,8,0),[(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9638366132438011),(-10878787173485114,-7500057029362498),(7083610973259400,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((270,20211,9,0),[(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,15523327851914095),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((270,20211,10,0),[(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,14317685408629398),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((270,20367,1,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(6100919049383694,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]),((270,20367,2,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(5039045917723471,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]),((270,20367,3,0),[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12821828123053185),(-10878787173485114,-9518938776799475),(0,2152720621883097)]),((270,20367,4,0),[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12896814858288754),(-10878787173485114,-9518938776799475),(0,2152720621883097)]),((270,20367,5,0),[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12319352505428204),(-10878787173485114,-9518938776799475),(0,2152720621883097)]),((270,20378,0,0),[(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(14148475504056880,15032755223060435),(-20397725950284588,-19037877553598949),(7534522176590839,8072702332061613),(-19037877553598949,-16318180760227671),(6914462256438827,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]),((270,20458,3,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(4305441243766194,8505924116632683),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]),((270,20458,5,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(4305441243766194,8208491265146388),(-10878787173485114,-5439393586742557),(4350862748168002,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]),((270,20458,6,0),[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(4363807174360975,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(0,2152720621883097)]),((270,21006,0,0),[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12129227102407250),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L20211S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20211S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20211S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L20211S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20211S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20211S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L20211S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20211S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20211S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L20211S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20211S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20211S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L20211S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20211S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20211S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L20367S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20367S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20367S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L20367S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20367S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20367S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L20367S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20367S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20367S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L20367S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20367S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20367S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L20367S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20367S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20367S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L20378S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20378S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20378S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L20458S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20458S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20458S1O0.localLedger at h
  simp at h
theorem linksP270L20458S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20458S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20458S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L20458S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20458S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20458S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L20458S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L20458S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L20458S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L21006S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L21006S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L21006S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0065
