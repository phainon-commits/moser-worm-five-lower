import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0029Block0000
import Cloud.Route.Crop.Target0029
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0029Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((29,132,2,0),[(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(833793552707612,4305441243766194),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(0,5439393586742556),(-3826712926832353,0)]),((29,334,1,0),[(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(2973226754250115,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]),((29,334,6,0),[(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(3081188485669321,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]),((29,334,7,0),[(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(990735713098159,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]),((29,334,8,0),[(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(3118680772423195,8610882487532388),(0,2719696793371278),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0029.rows batchQueries = true := by native_decide
theorem linksP29L132S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L132S0O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L132S0O0.localLedger at h
  simp at h
theorem linksP29L132S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L132S1O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L132S1O0.localLedger at h
  simp at h
theorem linksP29L132S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L132S2O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L132S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP29L132S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L132S4O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L132S4O0.localLedger at h
  simp at h
theorem linksP29L162S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L162S0O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L162S0O0.localLedger at h
  simp at h
theorem linksP29L162S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L162S1O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L162S1O0.localLedger at h
  simp at h
theorem linksP29L334S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L334S1O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L334S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP29L334S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L334S6O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L334S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP29L334S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L334S7O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L334S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP29L334S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P29L334S8O0.localLedger k = some b → Target0029.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P29L334S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0029Block0000
