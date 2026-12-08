import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0737Block0002
import Cloud.Route.Crop.Target0737
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0737Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((737,1026,13,0),[(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-1691510226635816),(10878787173485113,21757574346970226),(-17221764975064777,-9807536466536794),(-5439393586742557,0),(-12916323731298583,-10763603109415486)]),((737,1027,3,0),[(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,-63722692135560),(0,10878787173485113),(-15300161880298930,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0737.rows batchQueries = true := by native_decide
theorem linksP737L1026S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S5O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S5O0.localLedger at h
  simp at h
theorem linksP737L1026S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S6O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S6O0.localLedger at h
  simp at h
theorem linksP737L1026S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S7O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S7O0.localLedger at h
  simp at h
theorem linksP737L1026S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S8O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S8O0.localLedger at h
  simp at h
theorem linksP737L1026S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S9O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S9O0.localLedger at h
  simp at h
theorem linksP737L1026S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S10O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S10O0.localLedger at h
  simp at h
theorem linksP737L1026S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S11O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S11O0.localLedger at h
  simp at h
theorem linksP737L1026S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S12O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S12O0.localLedger at h
  simp at h
theorem linksP737L1026S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S13O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP737L1027S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1027S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1027S0O0.localLedger at h
  simp at h
theorem linksP737L1027S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1027S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1027S1O0.localLedger at h
  simp at h
theorem linksP737L1027S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1027S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1027S2O0.localLedger at h
  simp at h
theorem linksP737L1027S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1027S3O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1027S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP737L1027S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1027S4O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1027S4O0.localLedger at h
  simp at h
theorem linksP737L1027S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1027S5O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1027S5O0.localLedger at h
  simp at h
theorem linksP737L1027S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1027S6O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1027S6O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0737Block0002
