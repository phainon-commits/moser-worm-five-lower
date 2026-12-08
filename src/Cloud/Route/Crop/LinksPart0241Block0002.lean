import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0241Block0002
import Cloud.Route.Crop.Target0241
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0241Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((241,178,1,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12511186394003797,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583)]),((241,178,2,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-12870330089600114,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((241,182,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-12203175487712733,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-14530864197710906),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,182,4,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12027260562811999,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,-744977524024283)]),((241,229,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5619408588744048,10878787173485113),(-9734062940776021,-8610882487532389),(0,5439393586742556),(-11839963420357035,-11301783264886261),(0,5258751683672935),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0241.rows batchQueries = true := by native_decide
theorem linksP241L178S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L178S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L178S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP241L178S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L178S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L178S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP241L182S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP241L182S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S1O0.localLedger at h
  simp at h
theorem linksP241L182S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S2O0.localLedger at h
  simp at h
theorem linksP241L182S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S3O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S3O0.localLedger at h
  simp at h
theorem linksP241L182S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S4O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP241L182S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S5O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S5O0.localLedger at h
  simp at h
theorem linksP241L182S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S8O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S8O0.localLedger at h
  simp at h
theorem linksP241L182S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L182S9O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L182S9O0.localLedger at h
  simp at h
theorem linksP241L185S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L185S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L185S0O0.localLedger at h
  simp at h
theorem linksP241L185S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L185S7O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L185S7O0.localLedger at h
  simp at h
theorem linksP241L194S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L194S5O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L194S5O0.localLedger at h
  simp at h
theorem linksP241L194S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L194S9O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L194S9O0.localLedger at h
  simp at h
theorem linksP241L194S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L194S10O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L194S10O0.localLedger at h
  simp at h
theorem linksP241L229S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L229S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L229S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0241Block0002
