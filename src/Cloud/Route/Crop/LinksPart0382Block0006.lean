import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0006
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,3713,27,0),[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(0,2719696793371278),(3479661216091,2152720621883097)]),((382,3713,28,0),[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14251636697358292,14958332363542030),(8072702332061613,8316240426663182),(14958332363542030,15804943340933125),(9687242798473936,10225422953944710),(294408594264523,2719696793371278),(1419747172449592,2152720621883097)]),((382,3713,30,0),[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(14958332363542030,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(214846922383485,2152720621883097)]),((382,3713,31,0),[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4095295358817743)]),((382,3713,33,0),[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(14958332363542030,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,3690395091007342)]),((382,3713,35,0),[(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(868492887116576,2152720621883097)]),((382,3713,37,0),[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(20357711467595,2152720621883097)]),((382,3713,39,0),[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(14958332363542030,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(192181206178855,2152720621883097)]),((382,3717,1,0),[(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(2152720621883097,3969799132465347)]),((382,3718,13,0),[(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,3741454381566677)]),((382,3718,14,0),[(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4119667398849192)]),((382,3773,4,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,9687242798473936),(0,1359848396685639),(278094034398396,2152720621883097)]),((382,3777,4,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(313406578932623,2152720621883097)]),((382,3805,6,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(12238635570170752,13598483966856391),(7534522176590839,8543818484761289),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(195363990107510,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L3713S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S27O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L3713S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S28O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L3713S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S30O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L3713S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S31O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L3713S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S33O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L3713S34O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S34O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S34O0.localLedger at h
  simp at h
theorem linksP382L3713S35O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S35O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S35O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L3713S36O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S36O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S36O0.localLedger at h
  simp at h
theorem linksP382L3713S37O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S37O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S37O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L3713S39O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S39O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S39O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L3717S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3717S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3717S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L3718S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3718S13O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3718S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L3718S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3718S14O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3718S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L3773S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3773S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3773S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L3777S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3777S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3777S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L3805S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3805S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3805S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0006
