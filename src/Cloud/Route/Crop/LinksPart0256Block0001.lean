import Cloud.Route.Crop.Part0256Block0001
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0001
theorem linksP256L790S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L790S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L790S0O0.localLedger at h
  simp at h
theorem linksP256L790S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L790S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L790S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP256L790S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L790S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L790S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP256L974S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L974S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L974S0O0.localLedger at h
  simp at h
theorem linksP256L1998S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L1998S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L1998S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP256L2008S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L2008S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L2008S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP256L2008S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L2008S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L2008S1O0.localLedger at h
  simp at h
theorem linksP256L3100S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3100S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3100S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP256L3100S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3100S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3100S1O0.localLedger at h
  simp at h
theorem linksP256L3100S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3100S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3100S4O0.localLedger at h
  simp at h
theorem linksP256L3119S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3119S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3119S0O0.localLedger at h
  simp at h
theorem linksP256L3119S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3119S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3119S1O0.localLedger at h
  simp at h
theorem linksP256L3119S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3119S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3119S2O0.localLedger at h
  simp at h
theorem linksP256L3287S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3287S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3287S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP256L3287S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3287S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3287S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP256L3287S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3287S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3287S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0001
