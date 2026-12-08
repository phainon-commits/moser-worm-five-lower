import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0497Block0000
import Cloud.Route.Crop.Target0497
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0497Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((497,422,0,0),[(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,201615775932810547),(14081022329074988,21757574346970226),(-11971321531984416,-8610882487532389),(10878787173485113,21757574346970226),(-16748619680516994,-10856965251706667),(0,7743058294888485),(-15069044353181680,-12916323731298583)]),((497,422,1,0),[(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-12916323731298583)]),((497,434,1,0),[(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4873002883205933),(0,5439393586742556),(-13864418642548858,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,434,2,0),[(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15842953001212191,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,434,3,0),[(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-2471024955482478),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,434,4,0),[(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,434,5,0),[(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15319616710113230,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,434,6,0),[(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-16793518767362027,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0497.rows batchQueries = true := by native_decide
theorem linksP497L402S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L402S0O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L402S0O0.localLedger at h
  simp at h
theorem linksP497L402S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L402S1O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L402S1O0.localLedger at h
  simp at h
theorem linksP497L402S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L402S2O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L402S2O0.localLedger at h
  simp at h
theorem linksP497L402S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L402S3O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L402S3O0.localLedger at h
  simp at h
theorem linksP497L402S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L402S4O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L402S4O0.localLedger at h
  simp at h
theorem linksP497L402S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L402S5O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L402S5O0.localLedger at h
  simp at h
theorem linksP497L422S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L422S0O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L422S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP497L422S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L422S1O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L422S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP497L422S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L422S2O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L422S2O0.localLedger at h
  simp at h
theorem linksP497L422S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L422S3O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L422S3O0.localLedger at h
  simp at h
theorem linksP497L434S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L434S1O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L434S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP497L434S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L434S2O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L434S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP497L434S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L434S3O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L434S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP497L434S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L434S4O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L434S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP497L434S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L434S5O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L434S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP497L434S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L434S6O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L434S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0497Block0000
