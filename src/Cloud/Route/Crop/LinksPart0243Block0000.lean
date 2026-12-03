import Cloud.Route.Crop.Part0243Block0000
import Cloud.Route.Crop.Target0243
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0243Block0000
theorem linksP243L103S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L103S0O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L103S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP243L103S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L103S1O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L103S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP243L103S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L103S2O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L103S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP243L192S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L192S0O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L192S0O0.localLedger at h
  simp at h
theorem linksP243L192S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L192S1O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L192S1O0.localLedger at h
  simp at h
theorem linksP243L192S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L192S2O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L192S2O0.localLedger at h
  simp at h
theorem linksP243L192S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P243L192S5O0.localLedger k = some b → Target0243.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P243L192S5O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0243Block0000
