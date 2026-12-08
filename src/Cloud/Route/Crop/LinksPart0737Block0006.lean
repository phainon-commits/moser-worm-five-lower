import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0737Block0006
import Cloud.Route.Crop.Target0737
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0737Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((737,1032,27,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,-229061003383407),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]),((737,1032,28,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,-518548063975140),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]),((737,1032,31,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,-781456681005984),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]),((737,1032,32,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,-1070926447775148),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0737.rows batchQueries = true := by native_decide
theorem linksP737L1032S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S22O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S22O0.localLedger at h
  simp at h
theorem linksP737L1032S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S23O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S23O0.localLedger at h
  simp at h
theorem linksP737L1032S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S24O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S24O0.localLedger at h
  simp at h
theorem linksP737L1032S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S25O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S25O0.localLedger at h
  simp at h
theorem linksP737L1032S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S26O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S26O0.localLedger at h
  simp at h
theorem linksP737L1032S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S27O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP737L1032S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S28O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP737L1032S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S29O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S29O0.localLedger at h
  simp at h
theorem linksP737L1032S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S30O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S30O0.localLedger at h
  simp at h
theorem linksP737L1032S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S31O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP737L1032S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S32O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP737L1032S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S33O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S33O0.localLedger at h
  simp at h
theorem linksP737L1032S34O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S34O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S34O0.localLedger at h
  simp at h
theorem linksP737L1032S35O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S35O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S35O0.localLedger at h
  simp at h
theorem linksP737L1032S36O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S36O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S36O0.localLedger at h
  simp at h
theorem linksP737L1033S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0737Block0006
