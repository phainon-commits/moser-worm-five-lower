import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0960Block0000
import Cloud.Route.Crop.Target0960
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0960Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((960,214,0,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(0,2719696793371278),(-12087636179704498,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5779355685913967,-5439393586742557),(-8610882487532389,-4305441243766195)]),((960,214,1,0),[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(0,2719696793371278),(-12087636179704498,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5779355685913967,-5439393586742557),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0960.rows batchQueries = true := by native_decide
theorem linksP960L51S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P960L51S0O0.localLedger k = some b → Target0960.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P960L51S0O0.localLedger at h
  simp at h
theorem linksP960L51S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P960L51S1O0.localLedger k = some b → Target0960.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P960L51S1O0.localLedger at h
  simp at h
theorem linksP960L51S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P960L51S2O0.localLedger k = some b → Target0960.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P960L51S2O0.localLedger at h
  simp at h
theorem linksP960L51S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P960L51S3O0.localLedger k = some b → Target0960.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P960L51S3O0.localLedger at h
  simp at h
theorem linksP960L51S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P960L51S4O0.localLedger k = some b → Target0960.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P960L51S4O0.localLedger at h
  simp at h
theorem linksP960L51S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P960L51S5O0.localLedger k = some b → Target0960.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P960L51S5O0.localLedger at h
  simp at h
theorem linksP960L51S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P960L51S6O0.localLedger k = some b → Target0960.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P960L51S6O0.localLedger at h
  simp at h
theorem linksP960L51S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P960L51S7O0.localLedger k = some b → Target0960.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P960L51S7O0.localLedger at h
  simp at h
theorem linksP960L214S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P960L214S0O0.localLedger k = some b → Target0960.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P960L214S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP960L214S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P960L214S1O0.localLedger k = some b → Target0960.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P960L214S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0960Block0000
