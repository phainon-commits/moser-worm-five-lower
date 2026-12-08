import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0059
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0059
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,17854,24,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(70413239741982,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,25,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,26,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,-5439393586742557),(750008585240011,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,13845245557927246),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,27,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,-5439393586742557),(270152566959476,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,28,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,29,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,30,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,31,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,32,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-10878787173485114,-5439393586742557),(346148108511577,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,33,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(1106058127748340,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,34,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,35,0),[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-5439393586742557,0),(97279193103083,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,36,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,37,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,-5439393586742557),(3733597942088721,8610882487532388),(-5439393586742557,0),(9087934744828907,14300732418480095),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,38,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17854,39,0),[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,14300732418480095),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L17854S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S24O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L17854S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S25O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L17854S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S26O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L17854S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S27O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L17854S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S28O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L17854S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S29O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L17854S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S30O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L17854S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S31O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L17854S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S32O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L17854S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S33O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L17854S34O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S34O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S34O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L17854S35O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S35O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S35O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L17854S36O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S36O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S36O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L17854S37O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S37O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S37O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L17854S38O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S38O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S38O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L17854S39O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17854S39O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17854S39O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0059
