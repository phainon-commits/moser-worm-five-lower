import Cloud.Route.Crop.Part0651Block0002
import Cloud.Route.Crop.Target0651
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0651Block0002
theorem linksP651L319S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L319S7O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L319S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP651L324S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S0O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S0O0.localLedger at h
  simp at h
theorem linksP651L324S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S1O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP651L324S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S2O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP651L324S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S4O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP651L324S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S5O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP651L324S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S6O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP651L324S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S7O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0651Block0002
