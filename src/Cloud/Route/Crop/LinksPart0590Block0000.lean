import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0590Block0000
import Cloud.Route.Crop.Target0590
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0590Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((590,52,0,0),[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2690900777353871,3229080932824645),(-8159090380113836,-5439393586742557),(80149661848387,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]),((590,52,2,0),[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2690900777353871,3229080932824645),(-10878787173485114,-8159090380113836),(224546595116931,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]),((590,52,11,0),[(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(1821039516526514,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((590,52,12,0),[(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,7383330932780460),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((590,63,0,0),[(12969435878718806,14148475504056880),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(-5439393586742557,0),(4917952410366793,8417778223573907),(-5439393586742557,0),(0,4305441243766194)]),((590,63,1,0),[(12969435878718806,14148475504056880),(261746796825052290,268821034577080730),(0,7074237752028440),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(-5439393586742557,0),(4917947366335210,8417779664725788),(-5439393586742557,0),(0,3321406166337622)]),((590,70,0,0),[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8447569715252948),(-2719696793371279,0),(0,3917317424999703)]),((590,70,1,0),[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6421499682378734),(-5439393586742557,-2719696793371279),(0,2259304612104299)]),((590,70,2,0),[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7906500770837193),(-2719696793371279,0),(0,3799708622890699)]),((590,70,3,0),[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,5849517309544768),(-5439393586742557,-2719696793371279),(0,2177704430887928)]),((590,70,5,0),[(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,6972942038032189),(-10839316905774898,-5439393586742557),(639752540026637,4305441243766194)]),((590,73,0,0),[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8446546497417610),(-2719696793371279,0),(0,4305441243766194)]),((590,73,1,0),[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8446557306056715),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((590,73,2,0),[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7892734888072188),(-2719696793371279,0),(0,4305441243766194)]),((590,73,3,0),[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7892743534983472),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((590,73,4,0),[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,7129406456574265),(-2719696793371279,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0590.rows batchQueries = true := by native_decide
theorem linksP590L52S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L52S0O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L52S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP590L52S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L52S2O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L52S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP590L52S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L52S11O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L52S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP590L52S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L52S12O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L52S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP590L63S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L63S0O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L63S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP590L63S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L63S1O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L63S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP590L70S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L70S0O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L70S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP590L70S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L70S1O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L70S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP590L70S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L70S2O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L70S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP590L70S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L70S3O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L70S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP590L70S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L70S5O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L70S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP590L73S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L73S0O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L73S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP590L73S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L73S1O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L73S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP590L73S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L73S2O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L73S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP590L73S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L73S3O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L73S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP590L73S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L73S4O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L73S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0590Block0000
