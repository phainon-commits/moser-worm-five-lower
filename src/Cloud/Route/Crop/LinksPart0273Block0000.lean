import Cloud.Route.Crop.Part0273Block0000
import Cloud.Route.Crop.Target0273
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0273Block0000
theorem linksP273L80S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P273L80S0O0.localLedger k = some b → Target0273.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P273L80S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP273L80S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P273L80S1O0.localLedger k = some b → Target0273.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P273L80S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP273L80S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P273L80S2O0.localLedger k = some b → Target0273.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P273L80S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP273L88S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P273L88S1O0.localLedger k = some b → Target0273.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P273L88S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP273L88S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P273L88S6O0.localLedger k = some b → Target0273.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P273L88S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP273L88S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P273L88S7O0.localLedger k = some b → Target0273.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P273L88S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0273Block0000
