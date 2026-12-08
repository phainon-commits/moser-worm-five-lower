import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0044
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0044
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,3422,1,0),[(9432317002704587,14148475504056880),(297117985585194491,311266461089251372),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,2,0),[(9432317002704587,14148475504056880),(282969510081137611,297117985585194491),(0,7074237752028440),(-21757574346970227,-10878787173485114),(240118961764468,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,10363527818101864),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,3,0),[(9432317002704587,14148475504056880),(297117985585194491,311266461089251372),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,14095312791124591),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,7,0),[(9432317002704587,14148475504056880),(297117985585194491,311266461089251372),(0,7074237752028440),(-21757574346970227,-10878787173485114),(592705416303333,8610882487532388),(-10878787173485114,0),(8610882487532388,11341442323492855),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,9,0),[(9432317002704587,14148475504056880),(282969510081137611,297117985585194491),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,12601616512793575),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,10,0),[(9432317002704587,14148475504056880),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,14095312791124591),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,11,0),[(9432317002704587,14148475504056880),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14433541770051400),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,12,0),[(9432317002704587,14148475504056880),(282969510081137611,297117985585194491),(0,7074237752028440),(-10878787173485114,0),(0,3866952049070953),(-10878787173485114,0),(0,5302092164758928),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,13,0),[(9432317002704587,14148475504056880),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,6473186594582140),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,14,0),[(9432317002704587,14148475504056880),(282969510081137611,297117985585194491),(0,7074237752028440),(-10878787173485114,0),(202128036459851,7581928867708393),(-10878787173485114,-3583011982068259),(8610882487532388,9017068983396367),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,15,0),[(9432317002704587,14148475504056880),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,13489644213653834),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,16,0),[(9432317002704587,14148475504056880),(282969510081137611,297117985585194491),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,10624053490497873),(-10878787173485114,0),(8610882487532388,12059193606185848),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,17,0),[(9432317002704587,14148475504056880),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14433541770051400),(-10878787173485114,0),(8610882487532388,17125244548426913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,18,0),[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8185661978203292),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,3422,22,0),[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,13346676182475062),(-21757574346970227,-10878787173485114),(1769378545056962,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L3422S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L3422S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L3422S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L3422S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S6O0.localLedger at h
  simp at h
theorem linksP527L3422S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L3422S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L3422S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L3422S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L3422S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L3422S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L3422S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L3422S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S15O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L3422S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S16O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L3422S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S17O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L3422S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S18O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L3422S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L3422S22O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L3422S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0044
