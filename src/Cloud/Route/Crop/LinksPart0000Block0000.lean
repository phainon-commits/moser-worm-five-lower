import Cloud.Route.Crop.Part0000Block0000
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0000
theorem linksP0L206S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L206S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L206S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP0L206S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L206S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L206S1O0.localLedger at h
  simp at h
theorem linksP0L206S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L206S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L206S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP0L208S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L208S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L208S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP0L208S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L208S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L208S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP0L208S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L208S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L208S2O0.localLedger at h
  simp at h
theorem linksP0L208S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L208S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L208S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP0L238S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L238S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L238S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP0L238S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L238S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L238S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP0L246S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S0O0.localLedger at h
  simp at h
theorem linksP0L246S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP0L246S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S2O0.localLedger at h
  simp at h
theorem linksP0L246S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S3O0.localLedger at h
  simp at h
theorem linksP0L246S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S4O0.localLedger at h
  simp at h
theorem linksP0L246S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S5O0.localLedger at h
  simp at h
theorem linksP0L246S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0000
