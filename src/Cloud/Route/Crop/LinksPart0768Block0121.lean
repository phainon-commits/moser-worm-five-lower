import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0121
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0121
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27547,9,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9101333854440260),(-2719696793371279,-1359848396685640),(-2152720621883098,-555063970329801)]),((768,27547,10,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9101333854440260),(-1359848396685640,0),(-2152720621883098,-581423358804815)]),((768,27547,14,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10681691639392871,-8761907998876481),(-5439393586742557,-2719696793371279),(-2152720621883098,-1209228029164024)]),((768,27547,15,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-549512653285119)]),((768,27547,18,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9320232575336498),(-2719696793371279,0),(-4061686976382513,-2152720621883098)]),((768,27547,22,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-484066343500171)]),((768,27547,25,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-10002749135696825),(-5123884367215907,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27547,26,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9332006786202296),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27547,27,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9101333854440260),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,27547,28,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9101333854440260),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,27547,29,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9225099977959805),(-2719696793371279,-1359848396685640),(-4305441243766195,-2747543090299265)]),((768,27547,30,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-9562249534127926,-9149062643003164),(-14820235245576238,-13598483966856393),(-10763603109415486,-10170808341695544),(-2719696793371279,-1359848396685640),(-2152720621883098,-1587608220064706)]),((768,27547,31,0),[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-9491719561083603,-9149062643003164),(-14672154728100475,-13598483966856393),(-10763603109415486,-10246721737590441),(-1359848396685640,0),(-2152720621883098,-1656593998868797)]),((768,27548,0,0),[(73689976583629588,74279496396298625),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9823056951716623),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27548,1,0),[(73100456770960552,73689976583629588),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9753842029763491),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27548,2,0),[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13943145166914995),(-9264979532804157,-9149062643003164),(-15381302334065339,-14958332363542032),(-10763603109415486,-10560474192974447),(-3822713730363248,-2719696793371279),(-2152720621883098,-1971469111567914)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27547S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27547S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27547S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27547S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27547S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27547S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27547S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27547S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27547S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27547S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27547S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27547S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27547S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27547S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27547S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27547S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27547S22O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27547S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27547S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27547S25O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27547S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27547S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27547S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27547S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27547S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27547S27O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27547S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27547S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27547S28O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27547S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27547S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27547S29O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27547S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27547S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27547S30O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27547S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27547S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27547S31O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27547S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27548S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27548S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27548S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27548S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27548S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27548S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27548S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27548S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27548S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0121
