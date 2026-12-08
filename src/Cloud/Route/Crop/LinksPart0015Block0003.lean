import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0003
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,1072,20,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4945845905018874,8610882487532388),(-2719696793371279,0),(12916323731298582,16400817129646307),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,1072,22,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(4866738195980276,8610882487532388),(-2719696793371279,0),(12916323731298582,16499726265526528),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,1106,1,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4547474055228309,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]),((15,1106,2,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4497347189935824,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15368930765744967),(-2719696793371279,0),(0,2152720621883097)]),((15,1106,3,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4471943285157753,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]),((15,1106,10,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4765328661586938,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,16916322201425226),(-2719696793371279,0),(0,2152720621883097)]),((15,1106,12,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4689797891516382,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17016843986260016),(-2719696793371279,0),(0,2152720621883097)]),((15,1106,13,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(5264788668901432,8610882487532388),(-2719696793371279,0),(12916323731298582,15412037059650336),(-2719696793371279,0),(0,2152720621883097)]),((15,1106,14,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4396411794511257,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]),((15,1106,15,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(913727762349825,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L1072S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S20O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L1072S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S22O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L1106S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S0O0.localLedger at h
  simp at h
theorem linksP15L1106S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L1106S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L1106S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L1106S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S4O0.localLedger at h
  simp at h
theorem linksP15L1106S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S5O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S5O0.localLedger at h
  simp at h
theorem linksP15L1106S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S6O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S6O0.localLedger at h
  simp at h
theorem linksP15L1106S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S7O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S7O0.localLedger at h
  simp at h
theorem linksP15L1106S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S10O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L1106S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S11O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S11O0.localLedger at h
  simp at h
theorem linksP15L1106S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S12O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L1106S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S13O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP15L1106S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S14O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP15L1106S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1106S15O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1106S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0003
