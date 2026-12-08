import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0241Block0001
import Cloud.Route.Crop.Target0241
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0241Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((241,147,1,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(15456910205761515,16318180760227669),(-13462652880079107,-12916323731298583),(10878787173485113,11734550366038950),(-16683584819594003,-16145404664123229),(0,2104405284504727),(-7509153580033847,-4305441243766195)]),((241,147,9,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-16861530327494726,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,153,0,0),[(70742377520284405,75458536021636699),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,-349461316685441)]),((241,158,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-11488223642548114,-8610882487532389),(0,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]),((241,158,2,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-12692494829818269,-8610882487532389),(0,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]),((241,158,4,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17198957305399892,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,158,7,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,-1098903529236314)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0241.rows batchQueries = true := by native_decide
theorem linksP241L147S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L147S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L147S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP241L147S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L147S3O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L147S3O0.localLedger at h
  simp at h
theorem linksP241L147S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L147S4O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L147S4O0.localLedger at h
  simp at h
theorem linksP241L147S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L147S7O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L147S7O0.localLedger at h
  simp at h
theorem linksP241L147S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L147S8O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L147S8O0.localLedger at h
  simp at h
theorem linksP241L147S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L147S9O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L147S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP241L147S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L147S10O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L147S10O0.localLedger at h
  simp at h
theorem linksP241L153S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L153S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L153S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP241L158S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L158S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L158S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP241L158S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L158S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L158S1O0.localLedger at h
  simp at h
theorem linksP241L158S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L158S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L158S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP241L158S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L158S3O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L158S3O0.localLedger at h
  simp at h
theorem linksP241L158S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L158S4O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L158S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP241L158S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L158S7O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L158S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP241L158S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L158S10O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L158S10O0.localLedger at h
  simp at h
theorem linksP241L178S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L178S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L178S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0241Block0001
