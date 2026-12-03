import Cloud.Route.Crop.Part0480Block0000
import Cloud.Route.Crop.Target0480
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0480Block0000
theorem linksP480L34S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L34S2O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L34S2O0.localLedger at h
  simp at h
theorem linksP480L34S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L34S3O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L34S3O0.localLedger at h
  simp at h
theorem linksP480L34S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L34S4O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L34S4O0.localLedger at h
  simp at h
theorem linksP480L34S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L34S5O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L34S5O0.localLedger at h
  simp at h
theorem linksP480L36S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S0O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP480L36S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S4O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S4O0.localLedger at h
  simp at h
theorem linksP480L36S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S5O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S5O0.localLedger at h
  simp at h
theorem linksP480L36S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S6O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S6O0.localLedger at h
  simp at h
theorem linksP480L36S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S7O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S7O0.localLedger at h
  simp at h
theorem linksP480L36S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S8O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S8O0.localLedger at h
  simp at h
theorem linksP480L36S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S9O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S9O0.localLedger at h
  simp at h
theorem linksP480L52S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S0O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S0O0.localLedger at h
  simp at h
theorem linksP480L52S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S2O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S2O0.localLedger at h
  simp at h
theorem linksP480L52S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S4O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S4O0.localLedger at h
  simp at h
theorem linksP480L52S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S5O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S5O0.localLedger at h
  simp at h
theorem linksP480L52S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S6O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S6O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0480Block0000
