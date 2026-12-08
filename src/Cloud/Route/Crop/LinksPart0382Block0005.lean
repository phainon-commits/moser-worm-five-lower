import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0005
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,3711,14,0),[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(2152720621883097,4003745465016615)]),((382,3711,17,0),[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(43529271982371,2152720621883097)]),((382,3712,2,0),[(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(937109731039193,2152720621883097)]),((382,3712,3,0),[(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(937114775070775,2152720621883097)]),((382,3712,10,0),[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(14958332363542030,16318180760227669),(9687242798473936,10225422953944710),(0,1359848396685639),(260265544481532,2152720621883097)]),((382,3712,11,0),[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(14958332363542030,16318180760227669),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(230835781924561,2152720621883097)]),((382,3712,12,0),[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,3607023734129519)]),((382,3712,14,0),[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(14958332363542030,16318180760227669),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(2152720621883097,3597512852292452)]),((382,3712,15,0),[(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(942248878645978,2152720621883097)]),((382,3712,18,0),[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(14958332363542030,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(212367420572640,2152720621883097)]),((382,3713,15,0),[(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(813708939521420,2152720621883097)]),((382,3713,16,0),[(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(813682998787566,2152720621883097)]),((382,3713,17,0),[(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(809890607613350,2152720621883097)]),((382,3713,18,0),[(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(809866108031377,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L3711S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3711S14O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3711S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L3711S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3711S15O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3711S15O0.localLedger at h
  simp at h
theorem linksP382L3711S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3711S16O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3711S16O0.localLedger at h
  simp at h
theorem linksP382L3711S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3711S17O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3711S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L3712S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3712S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3712S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L3712S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3712S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3712S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L3712S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3712S10O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3712S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L3712S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3712S11O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3712S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L3712S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3712S12O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3712S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L3712S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3712S14O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3712S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L3712S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3712S15O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3712S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L3712S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3712S18O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3712S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L3713S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S15O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L3713S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S16O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L3713S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S17O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L3713S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3713S18O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3713S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0005
