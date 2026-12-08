import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0152
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0152
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27690,14,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8692423581521647),(-1359848396685640,0),(-2152720621883098,-149018707350136)]),((768,27690,17,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-932731511625448)]),((768,27690,18,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-825490356146621)]),((768,27690,19,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-262541123301250)]),((768,27690,20,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-224744753500535)]),((768,27690,25,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9037535501830959),(-2719696793371279,-1359848396685640),(-3917617905166842,-2152720621883098)]),((768,27690,27,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9099575649145734),(-1359848396685640,0),(-3892145545674434,-2152720621883098)]),((768,27690,32,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-867707459341562)]),((768,27690,33,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-274112852327800)]),((768,27690,34,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-317028193608969)]),((768,27694,1,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3016996698596574,-2152720621883098)]),((768,27697,0,0),[(71331897332953441,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13768465016442098),(-8879972565267777,-8610882487532389),(-14947728187859425,-13598483966856393),(-9687242798473938,-9076074064850264),(-4079545190056918,-2719696793371279),(-3869445241824666,-2152720621883098)]),((768,27697,4,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-13938446066027803,-13598483966856393),(-8973969895250402,-8610882487532389),(-14568426380330997,-13598483966856393),(-10230203975309128,-9207105035000713),(-4079545190056918,-2890703515254118),(-2152720621883098,-1728267525930503)]),((768,27697,6,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9627974706801800),(-4079545190056918,-2719696793371279),(-2152720621883098,-1041823106119169)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27690S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27690S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27690S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27690S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27690S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27690S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27690S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27690S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27690S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27690S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27690S19O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27690S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27690S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27690S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27690S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27690S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27690S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27690S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27690S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27690S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27690S26O0.localLedger at h
  simp at h
theorem linksP768L27690S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27690S27O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27690S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27690S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27690S32O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27690S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27690S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27690S33O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27690S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27690S34O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27690S34O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27690S34O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27694S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27694S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27694S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27697S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27697S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27697S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27697S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27697S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27697S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27697S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27697S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27697S5O0.localLedger at h
  simp at h
theorem linksP768L27697S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27697S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27697S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0152
