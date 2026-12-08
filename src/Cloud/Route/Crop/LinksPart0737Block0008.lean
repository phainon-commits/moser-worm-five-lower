import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0737Block0008
import Cloud.Route.Crop.Target0737
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0737Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((737,1033,24,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(169781706048682566,198078657056796327),(0,10878787173485113),(-7858227226863364,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,-1028908223539751)]),((737,1237,4,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8022445042523921,-4305441243766195),(0,5439393586742556),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]),((737,1237,5,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8415642436486623,-4305441243766195),(0,5439393586742556),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0737.rows batchQueries = true := by native_decide
theorem linksP737L1033S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S20O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S20O0.localLedger at h
  simp at h
theorem linksP737L1033S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S22O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S22O0.localLedger at h
  simp at h
theorem linksP737L1033S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S23O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S23O0.localLedger at h
  simp at h
theorem linksP737L1033S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S24O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP737L1033S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S25O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S25O0.localLedger at h
  simp at h
theorem linksP737L1033S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S28O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S28O0.localLedger at h
  simp at h
theorem linksP737L1033S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S29O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S29O0.localLedger at h
  simp at h
theorem linksP737L1033S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S30O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S30O0.localLedger at h
  simp at h
theorem linksP737L1033S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S31O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S31O0.localLedger at h
  simp at h
theorem linksP737L1033S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S32O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S32O0.localLedger at h
  simp at h
theorem linksP737L1033S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1033S33O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1033S33O0.localLedger at h
  simp at h
theorem linksP737L1224S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1224S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1224S0O0.localLedger at h
  simp at h
theorem linksP737L1224S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1224S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1224S1O0.localLedger at h
  simp at h
theorem linksP737L1224S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1224S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1224S2O0.localLedger at h
  simp at h
theorem linksP737L1237S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1237S4O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1237S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP737L1237S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1237S5O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1237S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0737Block0008
