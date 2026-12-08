import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0002
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,1072,1,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15369454624453623),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,1072,3,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15680832061538138),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,1072,10,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4502177931040127,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17022646784307890),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,1072,12,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4423070222001528,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17123166407414859),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,1072,13,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(5024952893481533,8610882487532388),(-2719696793371279,0),(12916323731298582,16157690483906695),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,1072,15,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(913690292400926,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,1072,17,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900188140430099,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12915252234875239),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,1072,18,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900190302157920,4305441243766194),(-2719696793371279,0),(8610882487532388,12916274732134637),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((15,1072,19,0),[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4343963233538870,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L761S36O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S36O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S36O0.localLedger at h
  simp at h
theorem linksP15L1072S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L1072S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L1072S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S5O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S5O0.localLedger at h
  simp at h
theorem linksP15L1072S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S6O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S6O0.localLedger at h
  simp at h
theorem linksP15L1072S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S7O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S7O0.localLedger at h
  simp at h
theorem linksP15L1072S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S8O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S8O0.localLedger at h
  simp at h
theorem linksP15L1072S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S10O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L1072S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S11O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S11O0.localLedger at h
  simp at h
theorem linksP15L1072S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S12O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L1072S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S13O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L1072S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S15O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L1072S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S16O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S16O0.localLedger at h
  simp at h
theorem linksP15L1072S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S17O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L1072S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S18O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP15L1072S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L1072S19O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L1072S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0002
