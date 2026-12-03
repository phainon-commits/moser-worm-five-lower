import Cloud.Route.Crop.Part0531Block0000
import Cloud.Route.Crop.Target0531
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0531Block0000
theorem linksP531L196S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L196S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L196S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP531L214S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L214S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L214S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP531L228S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L228S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L228S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP531L238S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L238S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L238S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP531L241S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L241S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L241S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP531L241S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L241S1O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L241S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP531L245S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L245S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L245S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP531L334S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L334S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L334S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP531L352S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L352S2O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L352S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0531Block0000
