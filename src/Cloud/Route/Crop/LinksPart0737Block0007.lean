import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0737Block0007
import Cloud.Route.Crop.Target0737
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0737Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((737,1033,4,0),[(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-15426068114361402,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,-1943468251100715)]),((737,1033,15,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-16762539766533241,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,-952887461829737)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0737.rows batchQueries = true := by native_decide
theorem linksP737L1033S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S1O0.localLedger at h
  simp at h
theorem linksP737L1033S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S2O0.localLedger at h
  simp at h
theorem linksP737L1033S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S3O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S3O0.localLedger at h
  simp at h
theorem linksP737L1033S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S4O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP737L1033S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S5O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S5O0.localLedger at h
  simp at h
theorem linksP737L1033S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S7O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S7O0.localLedger at h
  simp at h
theorem linksP737L1033S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S8O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S8O0.localLedger at h
  simp at h
theorem linksP737L1033S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S9O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S9O0.localLedger at h
  simp at h
theorem linksP737L1033S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S10O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S10O0.localLedger at h
  simp at h
theorem linksP737L1033S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S11O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S11O0.localLedger at h
  simp at h
theorem linksP737L1033S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S12O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S12O0.localLedger at h
  simp at h
theorem linksP737L1033S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S14O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S14O0.localLedger at h
  simp at h
theorem linksP737L1033S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S15O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP737L1033S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S17O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S17O0.localLedger at h
  simp at h
theorem linksP737L1033S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S18O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S18O0.localLedger at h
  simp at h
theorem linksP737L1033S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S19O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S19O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0737Block0007
