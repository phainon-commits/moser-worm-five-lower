import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0497Block0001
import Cloud.Route.Crop.Target0497
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0497Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((497,434,7,0),[(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-16916801384425578,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,434,8,0),[(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,-584987327405931),(16318180760227669,21757574346970226),(-11136131503104348,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,434,9,0),[(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-3870188876195136),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,434,10,0),[(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,-2092706013536728),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,434,11,0),[(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-3906278922169032),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,435,1,0),[(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-13555153934121535,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,435,2,0),[(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-14587038856870994,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,435,3,0),[(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-140990770798371),(0,5439393586742556),(-13508223543700573,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,435,4,0),[(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-14587158472477097,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,435,5,0),[(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-15930467669747195,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,435,6,0),[(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-16625271491042869,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,435,7,0),[(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-15930587285353298,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,435,8,0),[(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-16625391106648972,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,435,9,0),[(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444833195037143,-8610882487532389),(10878787173485113,16318180760227669),(-17026178326991689,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,435,10,0),[(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]),((497,435,11,0),[(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13250109638977013,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0497.rows batchQueries = true := by native_decide
theorem linksP497L434S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L434S7O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L434S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP497L434S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L434S8O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L434S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP497L434S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L434S9O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L434S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP497L434S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L434S10O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L434S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP497L434S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L434S11O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L434S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP497L435S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S1O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP497L435S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S2O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP497L435S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S3O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP497L435S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S4O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP497L435S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S5O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP497L435S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S6O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP497L435S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S7O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP497L435S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S8O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP497L435S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S9O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP497L435S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S10O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP497L435S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P497L435S11O0.localLedger k = some b → Target0497.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P497L435S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0497Block0001
