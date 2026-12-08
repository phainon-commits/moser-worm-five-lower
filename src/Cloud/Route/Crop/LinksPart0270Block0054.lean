import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0054
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0054
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,15650,3,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(5250050729192854,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((270,15650,5,0),[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12279203455182151),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((270,15807,0,0),[(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,9686907010085721),(-19037877553598949,-16318180760227671),(6837629405644006,8610882487532388),(-8499052479285246,-8159090380113836),(0,2152720621883097)]),((270,15807,1,0),[(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,9254993791422381),(-19037877553598949,-16318180760227671),(7221571001652536,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((270,15846,1,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(10763603109415485,12508072785365418),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]),((270,15888,0,0),[(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(227537705845445,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,9,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-16318180760227671),(1117631297926771,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17131226049308002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,10,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-16318180760227671),(1126391339633962,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,11,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-16318180760227671,-10878787173485114),(476027598309299,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17131226049308002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,12,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-16318180760227671,-10878787173485114),(483791083490946,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,13,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(2775184383372214,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15788727499970830),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,14,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1804175877793818,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,15448117017561067),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,19,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-16318180760227671),(3800234643327175,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14491004098416945),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,20,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1213659571197356,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,26,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,-5439393586742557),(1171894269117033,4750548207897879),(-21757574346970227,-16318180760227671),(8610882487532388,12041404027369764),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,27,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,-5439393586742557),(493352405643838,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16461986100649163),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L15650S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15650S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15650S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L15650S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15650S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15650S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L15807S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15807S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15807S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L15807S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15807S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15807S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L15846S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15846S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15846S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L15888S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L15888S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L15888S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L15888S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L15888S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L15888S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L15888S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L15888S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S19O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L15888S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S20O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L15888S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S26O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L15888S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S27O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0054
