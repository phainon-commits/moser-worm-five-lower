import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0144
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0144
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27671,6,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1113158683064837)]),((768,27671,7,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9249043275306728),(-5439393586742557,-4079545190056918),(-2152720621883098,-653543642949556)]),((768,27671,8,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9102367160338764),(-4079545190056918,-2719696793371279),(-2152720621883098,-531313066758959)]),((768,27671,12,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9102367160338764),(-2719696793371279,-1359848396685640),(-4297326838101584,-2152720621883098)]),((768,27671,14,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9838880799367352),(-1359848396685640,0),(-3241448898265316,-2152720621883098)]),((768,27671,15,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9059876238286478),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,27671,16,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9102367160338764),(-2719696793371279,-1359848396685640),(-2152720621883098,-555758605536326)]),((768,27671,18,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9102367160338764),(-1359848396685640,0),(-2152720621883098,-580204144313693)]),((768,27671,22,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-543876308279472)]),((768,27671,23,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-511706195421239)]),((768,27671,24,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-233830495532778)]),((768,27671,25,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-195459826707581)]),((768,27671,30,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8766833856004914),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27671,36,0),[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-639491691536220)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27671S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27671S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27671S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27671S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S11O0.localLedger at h
  simp at h
theorem linksP768L27671S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27671S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27671S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27671S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27671S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27671S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S22O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27671S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S23O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27671S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27671S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27671S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S30O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27671S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S31O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S31O0.localLedger at h
  simp at h
theorem linksP768L27671S36O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27671S36O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27671S36O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0144
