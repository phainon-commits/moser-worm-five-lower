import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0058
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0058
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,17854,8,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1872926028265405,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,9,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-21757574346970227,-16318180760227671),(3149253368421607,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,13845245557927246),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,10,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6081071505681887,8610882487532388),(-16318180760227671,-11674842723043181),(11536956193395964,13888368425079244),(-8159090380113836,-5439393586742557),(408609072175533,4305441243766194)]),((270,17854,11,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1376385794661328,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,13845245557927246),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,12,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1251319752145339,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,13,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(3841636054557607,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14873134166511362),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,14,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4783748023774913,8610882487532388),(-10878787173485114,-5439393586742557),(10161053905190630,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,15,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,16,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,17,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,18,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,19,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,6303395124022749),(-21757574346970227,-16318180760227671),(651470545969085,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,20,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,6303395124022749),(-16318180760227671,-10878787173485114),(348636257233706,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,21,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-5439393586742557,0),(0,6000562276439252),(-21757574346970227,-16318180760227671),(1635515711460823,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,22,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-16318180760227671,-10878787173485114),(648982397246955,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,23,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(1212343799530224,6164413318946155),(-21757574346970227,-16318180760227671),(8610882487532388,12230504050827558),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L17854S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L17854S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L17854S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L17854S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L17854S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L17854S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L17854S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L17854S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L17854S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S16O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L17854S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L17854S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S18O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L17854S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S19O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L17854S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S20O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L17854S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S21O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L17854S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S22O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L17854S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S23O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0058
