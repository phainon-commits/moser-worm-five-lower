import Cloud.Route.Crop.Part0135Block0000
import Cloud.Route.Crop.Target0135
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0135Block0000
theorem linksP135L55S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L55S0O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L55S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP135L55S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L55S1O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L55S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP135L55S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L55S2O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L55S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP135L55S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L55S3O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L55S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP135L55S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L55S5O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L55S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP135L55S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L55S6O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L55S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP135L270S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L270S1O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L270S1O0.localLedger at h
  simp at h
theorem linksP135L270S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L270S2O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L270S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0135Block0000
