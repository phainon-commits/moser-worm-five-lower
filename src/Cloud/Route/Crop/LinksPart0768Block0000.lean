import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0000
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,342,0,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8486164483195603,-4305441243766195),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((768,389,0,0),[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-11113699253504401,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195)]),((768,389,1,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-11216565792449185,-8610882487532389),(-21757574346970227,-16625544589324272),(-15281904647697540,-12916323731298583),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]),((768,389,2,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-11231442082738316,-8610882487532389),(-21757574346970227,-16318180760227671),(-16252465675616961,-12916323731298583),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]),((768,389,3,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-11231442082738316,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8814755758919838),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L12S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12S0O0.localLedger at h
  simp at h
theorem linksP768L12S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12S1O0.localLedger at h
  simp at h
theorem linksP768L12S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12S2O0.localLedger at h
  simp at h
theorem linksP768L12S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12S3O0.localLedger at h
  simp at h
theorem linksP768L12S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12S4O0.localLedger at h
  simp at h
theorem linksP768L12S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12S5O0.localLedger at h
  simp at h
theorem linksP768L12S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12S6O0.localLedger at h
  simp at h
theorem linksP768L12S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12S7O0.localLedger at h
  simp at h
theorem linksP768L12S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12S8O0.localLedger at h
  simp at h
theorem linksP768L61S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L61S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L61S3O0.localLedger at h
  simp at h
theorem linksP768L61S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L61S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L61S4O0.localLedger at h
  simp at h
theorem linksP768L342S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L342S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L342S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L389S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L389S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L389S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L389S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L389S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L389S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L389S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L389S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L389S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L389S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L389S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L389S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0000
