import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0002
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,865,5,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-13598483966856393),(215865816763182,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((270,865,6,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-13598483966856393,-10878787173485114),(512880013628117,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((270,865,7,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-13598483966856393),(4305441243766194,8393172716937776),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((270,911,0,0),[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,3495415167876053),(-21757574346970227,-16318180760227671),(80012752419715,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((270,911,3,0),[(9432317002704587,18864634005409174),(113187804032455044,120262041784483484),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,3438490389162030),(-16318180760227671,-10878787173485114),(143346333547471,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((270,911,7,0),[(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,4208608807746146),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((270,911,10,0),[(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(838098993951378,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((270,911,11,0),[(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(1594660496793198,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8352914859724726),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((270,911,19,0),[(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(521903786129487,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((270,911,20,0),[(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2309191525608636,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,6953981523312989),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((270,1198,2,0),[(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,6651637226217069),(-21757574346970227,-16318180760227671),(1515372643769505,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((270,1198,3,0),[(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,5063600263467836),(-21650710052708218,-16318180760227671),(3037482672581556,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((270,1198,5,0),[(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,5685146731784851),(-16318180760227671,-10878787173485114),(2137188607488221,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((270,1441,0,0),[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(5141925427035182,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]),((270,1441,1,0),[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(5151676260660394,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L865S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L865S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L865S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L865S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L865S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L865S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L865S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L865S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L865S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L911S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L911S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L911S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L911S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L911S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L911S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L911S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L911S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L911S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L911S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L911S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L911S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L911S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L911S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L911S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L911S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L911S19O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L911S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L911S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L911S20O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L911S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L911S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L911S21O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L911S21O0.localLedger at h
  simp at h
theorem linksP270L1198S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L1198S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L1198S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L1198S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L1198S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L1198S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L1198S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L1198S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L1198S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L1441S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L1441S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L1441S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L1441S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L1441S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L1441S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0002
