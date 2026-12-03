import Cloud.Route.Crop.Part0209Block0000
import Cloud.Route.Crop.Target0209
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0209Block0000
theorem linksP209L55S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L55S0O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L55S0O0.localLedger at h
  simp at h
theorem linksP209L55S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L55S1O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L55S1O0.localLedger at h
  simp at h
theorem linksP209L55S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L55S2O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L55S2O0.localLedger at h
  simp at h
theorem linksP209L55S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L55S3O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L55S3O0.localLedger at h
  simp at h
theorem linksP209L607S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S0O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S0O0.localLedger at h
  simp at h
theorem linksP209L607S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S1O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S1O0.localLedger at h
  simp at h
theorem linksP209L607S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S2O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S2O0.localLedger at h
  simp at h
theorem linksP209L607S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S3O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S3O0.localLedger at h
  simp at h
theorem linksP209L607S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S4O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S4O0.localLedger at h
  simp at h
theorem linksP209L607S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S5O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S5O0.localLedger at h
  simp at h
theorem linksP209L607S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S6O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S6O0.localLedger at h
  simp at h
theorem linksP209L607S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S7O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S7O0.localLedger at h
  simp at h
theorem linksP209L607S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S8O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S8O0.localLedger at h
  simp at h
theorem linksP209L607S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L607S9O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L607S9O0.localLedger at h
  simp at h
theorem linksP209L1106S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L1106S0O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L1106S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP209L1106S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P209L1106S1O0.localLedger k = some b → Target0209.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P209L1106S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0209Block0000
