import Cloud.Route.Crop.Part0115Block0002
import Cloud.Route.Crop.Target0115
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0115Block0002
theorem linksP115L472S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L472S7O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L472S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP115L472S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L472S8O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L472S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP115L472S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L472S9O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L472S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP115L652S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L652S0O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L652S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP115L821S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L821S0O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L821S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP115L821S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L821S1O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L821S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP115L821S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P115L821S2O0.localLedger k = some b → Target0115.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P115L821S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0115Block0002
