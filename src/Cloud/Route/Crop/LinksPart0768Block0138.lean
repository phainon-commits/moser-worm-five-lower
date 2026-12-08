import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0138
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0138
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27593,21,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10354135110719020,-8978046913921067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1424628353869721)]),((768,27593,22,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9298430109108443),(-2719696793371279,-1359848396685640),(-2152720621883098,-684699905459675)]),((768,27593,23,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9271088575626691),(-1359848396685640,0),(-2152720621883098,-692993013957500)]),((768,27595,1,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12918559768513574),(-10763603109415486,-10242332709537591),(-2719696793371279,-1723951276047631),(-3015365314667556,-2325080945669939)]),((768,27595,3,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-9685733912454783,-9149062643003164),(-13598483966856393,-12918559768513574),(-10763603109415486,-10257556317429984),(-1359848396685640,-236390701848945),(-2834895629247684,-2152720621883098)]),((768,27597,2,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12918559768513574,-12578597669342164),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3037478349125915,-2152720621883098)]),((768,27597,3,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12918559768513574,-12578597669342164),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1326707127603760)]),((768,27601,5,0),[(71921417145622478,73100456770960552),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-11898673470999344),(-10763603109415486,-10246955204195124),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]),((768,27604,3,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-11558711371827934,-10878787173485114),(-10763603109415486,-10368408278946052),(-1359848396685640,-205679755269980),(-3952572323458700,-3229080932824647)]),((768,27605,0,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9418152720738551,-9149062643003164),(-13073523137299846,-12238635570170754),(-10090877915077019,-9956332876209325),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,27605,1,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9418152720738551,-9149062643003164),(-13281030993730569,-12238635570170754),(-10225422953944712,-10090877915077019),(-4079545190056918,-2719696793371279),(-2152720621883098,-1112845953106712)]),((768,27605,2,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-632788173562871)]),((768,27605,3,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-360136649242160)]),((768,27605,4,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3674533052831772,-2152720621883098)]),((768,27605,5,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9676695728434606,-9149062643003164),(-13265276321370116,-12238635570170754),(-10225422953944712,-9704050232283283),(-1359848396685640,-252623836633810),(-2825011489073502,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27593S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27593S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27593S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27593S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27593S22O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27593S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27593S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27593S23O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27593S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27595S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27595S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27595S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27595S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27595S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27595S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27597S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27597S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27597S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27597S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27597S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27597S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27601S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27601S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27601S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27603S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27603S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27603S2O0.localLedger at h
  simp at h
theorem linksP768L27604S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27604S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27604S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27605S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27605S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27605S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27605S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27605S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27605S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27605S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27605S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27605S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27605S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27605S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27605S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27605S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27605S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27605S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27605S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27605S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27605S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0138
