import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0737Block0000
import Cloud.Route.Crop.Target0737
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0737Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((737,599,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-10028759044840756,-8610882487532389),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4590059372728784)]),((737,599,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-10549401102498639,-8610882487532389),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(-5439393586742557,0),(-8610882487532389,-4903252661183055)]),((737,599,2,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-11595103789480811,-8610882487532389),(8159090380113834,10878787173485113),(-14530864197710906,-13992684042240132),(-5439393586742557,0),(-8610882487532389,-5248715501975332)]),((737,654,3,0),[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-12205130410238982,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]),((737,658,7,0),[(66026219018932111,75458536021636699),(325414936593308252,328952055469322472),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12050311787144733,-8610882487532389),(10878787173485113,16318180760227669),(-16943492237833167,-15069044353181680),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0737.rows batchQueries = true := by native_decide
theorem linksP737L65S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L65S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L65S1O0.localLedger at h
  simp at h
theorem linksP737L65S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L65S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L65S2O0.localLedger at h
  simp at h
theorem linksP737L65S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L65S3O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L65S3O0.localLedger at h
  simp at h
theorem linksP737L65S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L65S4O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L65S4O0.localLedger at h
  simp at h
theorem linksP737L65S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L65S5O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L65S5O0.localLedger at h
  simp at h
theorem linksP737L65S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L65S7O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L65S7O0.localLedger at h
  simp at h
theorem linksP737L65S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L65S8O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L65S8O0.localLedger at h
  simp at h
theorem linksP737L277S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L277S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L277S0O0.localLedger at h
  simp at h
theorem linksP737L277S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L277S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L277S1O0.localLedger at h
  simp at h
theorem linksP737L277S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L277S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L277S2O0.localLedger at h
  simp at h
theorem linksP737L599S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L599S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L599S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP737L599S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L599S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L599S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP737L599S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L599S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L599S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP737L654S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L654S3O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L654S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP737L658S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L658S6O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L658S6O0.localLedger at h
  simp at h
theorem linksP737L658S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L658S7O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L658S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0737Block0000
