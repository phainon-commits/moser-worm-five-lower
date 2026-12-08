import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0753Block0002
import Cloud.Route.Crop.Target0753
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0753Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((753,403,0,0),[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]),((753,403,1,0),[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]),((753,403,2,0),[(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-16865252102226785,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0753.rows batchQueries = true := by native_decide
theorem linksP753L298S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L298S15O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L298S15O0.localLedger at h
  simp at h
theorem linksP753L298S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L298S16O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L298S16O0.localLedger at h
  simp at h
theorem linksP753L298S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L298S17O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L298S17O0.localLedger at h
  simp at h
theorem linksP753L298S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L298S18O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L298S18O0.localLedger at h
  simp at h
theorem linksP753L298S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L298S19O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L298S19O0.localLedger at h
  simp at h
theorem linksP753L298S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L298S20O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L298S20O0.localLedger at h
  simp at h
theorem linksP753L298S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L298S21O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L298S21O0.localLedger at h
  simp at h
theorem linksP753L298S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L298S22O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L298S22O0.localLedger at h
  simp at h
theorem linksP753L298S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L298S23O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L298S23O0.localLedger at h
  simp at h
theorem linksP753L298S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L298S24O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L298S24O0.localLedger at h
  simp at h
theorem linksP753L298S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L298S25O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L298S25O0.localLedger at h
  simp at h
theorem linksP753L298S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L298S26O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L298S26O0.localLedger at h
  simp at h
theorem linksP753L298S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L298S27O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L298S27O0.localLedger at h
  simp at h
theorem linksP753L403S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L403S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L403S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP753L403S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L403S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L403S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP753L403S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L403S2O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L403S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0753Block0002
