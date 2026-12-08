import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0655Block0002
import Cloud.Route.Crop.Target0655
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0655Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((655,3187,1,0),[(4716158501352293,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,16863061551368032),(-5439393586742557,0),(6458161865649291,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0655.rows batchQueries = true := by native_decide
theorem linksP655L3187S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3187S1O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3187S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP655L3783S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S0O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S0O0.localLedger at h
  simp at h
theorem linksP655L3783S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S1O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S1O0.localLedger at h
  simp at h
theorem linksP655L3783S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S2O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S2O0.localLedger at h
  simp at h
theorem linksP655L3783S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S3O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S3O0.localLedger at h
  simp at h
theorem linksP655L3783S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S4O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S4O0.localLedger at h
  simp at h
theorem linksP655L3783S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S5O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S5O0.localLedger at h
  simp at h
theorem linksP655L3783S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S6O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S6O0.localLedger at h
  simp at h
theorem linksP655L3783S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S7O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S7O0.localLedger at h
  simp at h
theorem linksP655L3783S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S8O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S8O0.localLedger at h
  simp at h
theorem linksP655L3783S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S9O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S9O0.localLedger at h
  simp at h
theorem linksP655L3783S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S10O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S10O0.localLedger at h
  simp at h
theorem linksP655L3783S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S11O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S11O0.localLedger at h
  simp at h
theorem linksP655L3783S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S12O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S12O0.localLedger at h
  simp at h
theorem linksP655L3783S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S13O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S13O0.localLedger at h
  simp at h
theorem linksP655L3783S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S14O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S14O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0655Block0002
