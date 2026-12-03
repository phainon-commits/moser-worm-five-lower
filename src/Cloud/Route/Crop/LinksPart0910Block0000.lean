import Cloud.Route.Crop.Part0910Block0000
import Cloud.Route.Crop.Target0910
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0910Block0000
theorem linksP910L1202S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S0O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP910L1202S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S1O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP910L1202S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S2O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP910L1202S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S3O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP910L1202S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S4O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP910L1202S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S5O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP910L1202S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S6O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP910L1202S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S7O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP910L1202S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S8O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP910L1362S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1362S0O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1362S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP910L1362S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1362S1O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1362S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0910Block0000
