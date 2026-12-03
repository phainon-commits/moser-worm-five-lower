import Cloud.Route.Crop.Part0031Block0000
import Cloud.Route.Crop.Target0031
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0031Block0000
theorem linksP31L77S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L77S0O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L77S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP31L77S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L77S1O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L77S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP31L106S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L106S0O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L106S0O0.localLedger at h
  simp at h
theorem linksP31L106S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L106S2O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L106S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP31L106S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L106S3O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L106S3O0.localLedger at h
  simp at h
theorem linksP31L109S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L109S0O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L109S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP31L109S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L109S1O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L109S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP31L109S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L109S2O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L109S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP31L109S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L109S4O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L109S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0031Block0000
