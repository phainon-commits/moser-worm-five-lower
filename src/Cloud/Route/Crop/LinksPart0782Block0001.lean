import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0782Block0001
import Cloud.Route.Crop.Target0782
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0782Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((782,1246,9,0),[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-5439393586742557,0),(0,7257986747951484),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,10,0),[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-5439393586742557,0),(0,7257958645489809),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,12,0),[(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-10878787173485114,-5439393586742557),(3081182000485858,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,13443369547338617),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,14,0),[(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-5439393586742557,0),(1206353651737851,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,13443369547338617),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,16,0),[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-10878787173485114,-5439393586742557),(1344118404051144,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,13066141557366601),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,18,0),[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-5439393586742557,0),(661828104536097,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,13066141557366601),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,20,0),[(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,21,0),[(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-5439393586742557,0),(1806421912999980,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14743132899379715),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,22,0),[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-10878787173485114,-5439393586742557),(3051042470627614,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,13078456200187682),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,23,0),[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-5439393586742557,0),(642664387401710,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,13078456200187682),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,24,0),[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-5439393586742557,0),(2515972320915516,8610882487532388),(-5439393586742557,0),(8610882487532388,12775621911452304),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1269,0,0),[(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,11881341773157374),(-21757574346970227,-10878787173485114),(2418481999061902,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0782.rows batchQueries = true := by native_decide
theorem linksP782L1246S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S9O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP782L1246S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S10O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP782L1246S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S11O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S11O0.localLedger at h
  simp at h
theorem linksP782L1246S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S12O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP782L1246S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S13O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S13O0.localLedger at h
  simp at h
theorem linksP782L1246S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S14O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP782L1246S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S15O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S15O0.localLedger at h
  simp at h
theorem linksP782L1246S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S16O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP782L1246S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S17O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S17O0.localLedger at h
  simp at h
theorem linksP782L1246S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S18O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP782L1246S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S20O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP782L1246S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S21O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP782L1246S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S22O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP782L1246S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S23O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP782L1246S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S24O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP782L1269S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S0O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0782Block0001
