import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0001
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,761,15,0),[(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,6277660474888044),(-21757574346970227,-10878787173485114),(579574360941802,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((15,761,19,0),[(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16660019824615779),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((15,761,20,0),[(9432317002704587,18864634005409174),(84890853024341283,99039328528398163),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16660020545191720),(-10878787173485114,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L761S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S11O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S11O0.localLedger at h
  simp at h
theorem linksP15L761S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S12O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S12O0.localLedger at h
  simp at h
theorem linksP15L761S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S13O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S13O0.localLedger at h
  simp at h
theorem linksP15L761S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S14O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S14O0.localLedger at h
  simp at h
theorem linksP15L761S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S15O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L761S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S16O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S16O0.localLedger at h
  simp at h
theorem linksP15L761S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S19O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L761S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S20O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L761S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S23O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S23O0.localLedger at h
  simp at h
theorem linksP15L761S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S24O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S24O0.localLedger at h
  simp at h
theorem linksP15L761S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S26O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S26O0.localLedger at h
  simp at h
theorem linksP15L761S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S27O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S27O0.localLedger at h
  simp at h
theorem linksP15L761S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S29O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S29O0.localLedger at h
  simp at h
theorem linksP15L761S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S30O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S30O0.localLedger at h
  simp at h
theorem linksP15L761S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S33O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S33O0.localLedger at h
  simp at h
theorem linksP15L761S34O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L761S34O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L761S34O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0001
