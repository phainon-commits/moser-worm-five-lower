import Cloud.Route.Crop.Part0113Block0046
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0046
theorem linksP113L6187S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6187S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6187S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP113L6626S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6626S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6626S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP113L6626S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6626S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6626S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP113L6652S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6652S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6652S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP113L6652S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6652S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6652S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP113L6655S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6655S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6655S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP113L6655S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6655S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6655S2O0.localLedger at h
  simp at h
theorem linksP113L6683S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6683S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6683S4O0.localLedger at h
  simp at h
theorem linksP113L6683S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6683S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6683S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP113L6700S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L6700S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L6700S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0046
