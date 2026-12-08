import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0118
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0118
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27537,9,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8851277429882021),(-1359848396685640,0),(-2152720621883098,-331026101826777)]),((768,27537,13,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-956176170421628)]),((768,27537,14,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-345756835775951)]),((768,27537,17,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9171342130503749),(-2719696793371279,0),(-4253700288367261,-2152720621883098)]),((768,27537,21,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-271993638487145)]),((768,27537,24,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-9738404410816806),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27537,25,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9086368933310463),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27537,26,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9462723585242739),(-5439393586742557,-2719696793371279),(-4305441243766195,-2994765489683992)]),((768,27537,27,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9664684448084423),(-5439393586742557,-2719696793371279),(-2152720621883098,-1125035215714168)]),((768,27537,28,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8851277429882021),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27537,29,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8851277429882021),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,27537,30,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8906767541898749),(-2719696793371279,-1359848396685640),(-4305441243766195,-2448261961525897)]),((768,27537,31,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-15562829824965687,-13598483966856393),(-10763603109415486,-9834341170942962),(-2719696793371279,-1359848396685640),(-2152720621883098,-1245508307186180)]),((768,27537,32,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-15432408462060799,-13598483966856393),(-10763603109415486,-9911104125871567),(-1359848396685640,0),(-2152720621883098,-1305731882555259)]),((768,27538,0,0),[(73100456770960552,74279496396298625),(346416579919642684,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9418152720738551,-9149062643003164),(-16218218142322614,-14958332363542032),(-10763603109415486,-10209400947910377),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((768,27538,1,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9816573929981031),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27537S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27537S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27537S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27537S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27537S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27537S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27537S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27537S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27537S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S27O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27537S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S28O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27537S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S29O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27537S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S30O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27537S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S31O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27537S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27537S32O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27537S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27538S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27538S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27538S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27538S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27538S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27538S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0118
