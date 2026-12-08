import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0104
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0104
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27494,6,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8940232529721843),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27494,7,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8707797069209639),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,27494,9,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9703333979798546),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,27494,10,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9005639207830070),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27494,13,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10638364849249746,-8903282116075134),(-5439393586742557,-4079545190056918),(-2152720621883098,-1289903711448888)]),((768,27494,14,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8624798970668933),(-4079545190056918,-2719696793371279),(-2152720621883098,-1036612621494287)]),((768,27494,15,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9673667147757191),(-5439393586742557,-4079545190056918),(-2152720621883098,-809831520386239)]),((768,27494,16,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9243713175075742),(-4079545190056918,-2719696793371279),(-2152720621883098,-411365275147484)]),((768,27494,17,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8671664509255261),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((768,27494,19,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8941185131115025),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27494,20,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8940232529721843),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27494,21,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9297016339113418),(-1359848396685640,0),(-4059959035277484,-2152720621883098)]),((768,27494,24,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1008146989545544)]),((768,27494,25,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9132027507196656),(-2719696793371279,-1359848396685640),(-2152720621883098,-332854923563460)]),((768,27494,26,0),[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9014748728868345),(-1359848396685640,0),(-2152720621883098,-250103982570303)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27494S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27494S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27494S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27494S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27494S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S12O0.localLedger at h
  simp at h
theorem linksP768L27494S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27494S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27494S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27494S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27494S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27494S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S19O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27494S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27494S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27494S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27494S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27494S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27494S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27494S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0104
