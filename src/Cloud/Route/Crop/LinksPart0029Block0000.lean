import Cloud.Route.Crop.Part0029Block0000
import Cloud.Route.Crop.Target0029
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0029Block0000
theorem linksP29L132S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L132S0O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L132S0O0.localLedger at h
  simp at h
theorem linksP29L132S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L132S1O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L132S1O0.localLedger at h
  simp at h
theorem linksP29L132S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L132S2O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L132S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP29L132S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L132S4O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L132S4O0.localLedger at h
  simp at h
theorem linksP29L162S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L162S0O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L162S0O0.localLedger at h
  simp at h
theorem linksP29L162S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L162S1O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L162S1O0.localLedger at h
  simp at h
theorem linksP29L334S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L334S1O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L334S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP29L334S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L334S6O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L334S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP29L334S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L334S7O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L334S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP29L334S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L334S8O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L334S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0029Block0000
