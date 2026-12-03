import Cloud.Route.Crop.Part0321Block0002
import Cloud.Route.Crop.Target0321
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0321Block0002
theorem linksP321L249S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L249S4O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L249S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP321L251S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L251S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L251S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP321L310S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L310S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L310S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP321L310S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L310S1O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L310S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP321L310S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L310S2O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L310S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP321L310S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L310S3O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L310S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP321L310S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L310S4O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L310S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP321L315S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L315S0O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L315S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP321L315S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P321L315S1O0.localLedger k = some b → Target0321.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P321L315S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0321Block0002
