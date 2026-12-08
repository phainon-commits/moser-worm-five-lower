import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0193Block0000
import Cloud.Route.Crop.Target0193
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0193Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((193,182,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-8584042474905141,-4305441243766195),(-5439393586742557,0),(-6996342021120067,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]),((193,182,4,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-8479312526578536,-4305441243766195),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(-5439393586742557,0),(-4305441243766195,0)]),((193,188,0,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,15966908636204056),(-8250754485201513,-4305441243766195),(-5089447322449241,0),(-6996342021120067,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0193.rows batchQueries = true := by native_decide
theorem linksP193L182S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P193L182S0O0.localLedger k = some b → Target0193.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P193L182S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP193L182S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P193L182S4O0.localLedger k = some b → Target0193.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P193L182S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP193L188S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P193L188S0O0.localLedger k = some b → Target0193.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P193L188S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP193L337S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P193L337S0O0.localLedger k = some b → Target0193.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P193L337S0O0.localLedger at h
  simp at h
theorem linksP193L337S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P193L337S1O0.localLedger k = some b → Target0193.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P193L337S1O0.localLedger at h
  simp at h
theorem linksP193L337S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P193L337S2O0.localLedger k = some b → Target0193.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P193L337S2O0.localLedger at h
  simp at h
theorem linksP193L337S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P193L337S6O0.localLedger k = some b → Target0193.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P193L337S6O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0193Block0000
