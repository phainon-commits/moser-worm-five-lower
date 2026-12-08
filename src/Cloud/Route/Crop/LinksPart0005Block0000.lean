import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0005Block0000
import Cloud.Route.Crop.Target0005
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0005Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((5,73,4,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,3411553098782831),(-16318180760227671,-10878787173485114),(-12436291171912655,-8610882487532389)]),((5,80,1,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-10541853790099107,-8610882487532389)]),((5,98,0,0),[(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(0,5229270760224198),(-16318180760227671,-10878787173485114),(-8610882487532389,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0005.rows batchQueries = true := by native_decide
theorem linksP5L73S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L73S0O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L73S0O0.localLedger at h
  simp at h
theorem linksP5L73S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L73S1O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L73S1O0.localLedger at h
  simp at h
theorem linksP5L73S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L73S2O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L73S2O0.localLedger at h
  simp at h
theorem linksP5L73S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L73S3O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L73S3O0.localLedger at h
  simp at h
theorem linksP5L73S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L73S4O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L73S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP5L80S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L80S0O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L80S0O0.localLedger at h
  simp at h
theorem linksP5L80S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L80S1O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L80S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP5L98S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S0O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP5L98S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S1O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S1O0.localLedger at h
  simp at h
theorem linksP5L98S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S2O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S2O0.localLedger at h
  simp at h
theorem linksP5L98S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S3O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S3O0.localLedger at h
  simp at h
theorem linksP5L98S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S4O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S4O0.localLedger at h
  simp at h
theorem linksP5L98S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S5O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S5O0.localLedger at h
  simp at h
theorem linksP5L98S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S6O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S6O0.localLedger at h
  simp at h
theorem linksP5L98S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S7O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S7O0.localLedger at h
  simp at h
theorem linksP5L98S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P5L98S8O0.localLedger k = some b → Target0005.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P5L98S8O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0005Block0000
