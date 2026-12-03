import Cloud.Route.Crop.Part0992Block0002
import Cloud.Route.Crop.Target0992
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0992Block0002
theorem linksP992L1944S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S0O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S0O0.localLedger at h
  simp at h
theorem linksP992L1944S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S1O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S1O0.localLedger at h
  simp at h
theorem linksP992L1944S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S2O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S2O0.localLedger at h
  simp at h
theorem linksP992L1944S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S3O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S3O0.localLedger at h
  simp at h
theorem linksP992L1944S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S4O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S4O0.localLedger at h
  simp at h
theorem linksP992L1944S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S5O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S5O0.localLedger at h
  simp at h
theorem linksP992L1944S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S6O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S6O0.localLedger at h
  simp at h
theorem linksP992L1944S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S8O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S8O0.localLedger at h
  simp at h
theorem linksP992L1944S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L1944S9O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L1944S9O0.localLedger at h
  simp at h
theorem linksP992L2086S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L2086S1O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L2086S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP992L2097S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L2097S0O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L2097S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP992L2097S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P992L2097S1O0.localLedger k = some b → Target0992.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P992L2097S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0992Block0002
