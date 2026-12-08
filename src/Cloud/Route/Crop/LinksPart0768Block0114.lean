import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0114
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0114
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27533,33,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8986274450008318),(-5439393586742557,-2719696793371279),(-2152720621883098,-511167204617835)]),((768,27533,37,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9195897917399994),(-2719696793371279,-1359848396685640),(-2152720621883098,-633932448156194)]),((768,27533,38,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9293866701678021),(-1359848396685640,0),(-2152720621883098,-698738165930144)]),((768,27534,0,0),[(74279496396298625,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9418152720738551,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-9790445846382878),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27534,1,0),[(74279496396298625,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9418152720738551,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-10190391434027232),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,27534,2,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8698690430475126),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27534,3,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9635958688221204,-9149062643003164),(-14958332363542032,-13598483966856393),(-10367841906256915,-9006983802534818),(-5439393586742557,-2719696793371279),(-2152720621883098,-1514414277768800)]),((768,27534,4,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-9452021591376226),(-5439393586742557,-2719696793371279),(-2152720621883098,-840780977601469)]),((768,27534,5,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8620268709731768),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,27534,7,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8678896209392907),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27534,8,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9356553926187256),(-1359848396685640,0),(-4070695616789135,-2152720621883098)]),((768,27534,9,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8678896209392907),(-2719696793371279,-1359848396685640),(-2152720621883098,-130437215575576)]),((768,27534,10,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8678896209392907),(-1359848396685640,0),(-2152720621883098,-144425756306159)]),((768,27534,13,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-782108081656087)]),((768,27534,14,0),[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-269737515217817)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27533S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27533S33O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27533S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27533S37O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27533S37O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27533S37O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27533S38O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27533S38O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27533S38O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27534S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27534S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27534S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27534S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27534S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27534S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27534S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27534S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27534S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27534S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27534S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27534S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27534S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27534S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27534S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27534S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27534S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27534S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27534S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27534S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27534S6O0.localLedger at h
  simp at h
theorem linksP768L27534S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27534S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27534S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27534S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27534S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27534S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27534S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27534S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27534S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27534S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27534S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27534S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27534S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27534S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27534S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27534S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27534S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27534S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0114
