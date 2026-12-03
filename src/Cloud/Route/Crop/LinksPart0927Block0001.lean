import Cloud.Route.Crop.Part0927Block0001
import Cloud.Route.Crop.Target0927
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0927Block0001
theorem linksP927L179S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S5O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP927L179S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S6O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP927L179S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S12O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP927L179S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S13O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP927L179S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S14O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP927L179S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P927L179S16O0.localLedger k = some b → Target0927.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P927L179S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0927Block0001
