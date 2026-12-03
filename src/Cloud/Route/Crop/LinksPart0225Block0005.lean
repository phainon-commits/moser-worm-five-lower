import Cloud.Route.Crop.Part0225Block0005
import Cloud.Route.Crop.Target0225
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0225Block0005
theorem linksP225L474S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L474S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L474S1O0.localLedger at h
  simp at h
theorem linksP225L474S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L474S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L474S2O0.localLedger at h
  simp at h
theorem linksP225L474S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L474S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L474S3O0.localLedger at h
  simp at h
theorem linksP225L474S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L474S8O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L474S8O0.localLedger at h
  simp at h
theorem linksP225L474S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L474S9O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L474S9O0.localLedger at h
  simp at h
theorem linksP225L482S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L482S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L482S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP225L482S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L482S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L482S1O0.localLedger at h
  simp at h
theorem linksP225L482S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L482S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L482S2O0.localLedger at h
  simp at h
theorem linksP225L482S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L482S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L482S3O0.localLedger at h
  simp at h
theorem linksP225L674S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L674S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L674S1O0.localLedger at h
  simp at h
theorem linksP225L674S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L674S4O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L674S4O0.localLedger at h
  simp at h
theorem linksP225L674S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L674S5O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L674S5O0.localLedger at h
  simp at h
theorem linksP225L674S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L674S7O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L674S7O0.localLedger at h
  simp at h
theorem linksP225L1031S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1031S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1031S2O0.localLedger at h
  simp at h
theorem linksP225L1031S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1031S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1031S3O0.localLedger at h
  simp at h
theorem linksP225L1031S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L1031S4O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L1031S4O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0225Block0005
