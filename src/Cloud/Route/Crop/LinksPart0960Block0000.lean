import Cloud.Route.Crop.Part0960Block0000
import Cloud.Route.Crop.Target0960
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0960Block0000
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
    decide +kernel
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
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0960Block0000
