import Cloud.Route.Crop.Part0882Block0004
import Cloud.Route.Crop.Target0882
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0882Block0004
theorem linksP882L3974S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3974S4O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3974S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP882L3974S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3974S5O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3974S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP882L3974S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3974S6O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3974S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP882L3974S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3974S7O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3974S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP882L3976S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3976S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3976S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP882L3976S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3976S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3976S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP882L3976S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3976S2O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3976S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP882L3976S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3976S6O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3976S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP882L3976S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L3976S8O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L3976S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0882Block0004
