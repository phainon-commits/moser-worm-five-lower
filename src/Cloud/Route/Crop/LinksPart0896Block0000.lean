import Cloud.Route.Crop.Part0896Block0000
import Cloud.Route.Crop.Target0896
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0896Block0000
theorem linksP896L722S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P896L722S0O0.localLedger k = some b → Target0896.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P896L722S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP896L780S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P896L780S0O0.localLedger k = some b → Target0896.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P896L780S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP896L1025S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P896L1025S1O0.localLedger k = some b → Target0896.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P896L1025S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP896L2373S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P896L2373S2O0.localLedger k = some b → Target0896.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P896L2373S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
theorem linksP896L2814S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P896L2814S3O0.localLedger k = some b → Target0896.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P896L2814S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    decide +kernel
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0896Block0000
