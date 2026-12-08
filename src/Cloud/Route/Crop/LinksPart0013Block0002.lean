import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0013Block0002
import Cloud.Route.Crop.Target0013
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0013Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((13,799,15,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12073591434050566),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((13,804,4,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,7630564861380233),(-16318180760227671,-10878787173485114),(6194400086705038,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0013.rows batchQueries = true := by native_decide
theorem linksP13L799S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L799S12O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L799S12O0.localLedger at h
  simp at h
theorem linksP13L799S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L799S13O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L799S13O0.localLedger at h
  simp at h
theorem linksP13L799S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L799S15O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L799S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP13L804S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L804S0O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L804S0O0.localLedger at h
  simp at h
theorem linksP13L804S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L804S1O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L804S1O0.localLedger at h
  simp at h
theorem linksP13L804S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L804S2O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L804S2O0.localLedger at h
  simp at h
theorem linksP13L804S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L804S3O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L804S3O0.localLedger at h
  simp at h
theorem linksP13L804S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L804S4O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L804S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP13L831S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L831S0O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L831S0O0.localLedger at h
  simp at h
theorem linksP13L831S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L831S1O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L831S1O0.localLedger at h
  simp at h
theorem linksP13L831S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L831S2O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L831S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0013Block0002
