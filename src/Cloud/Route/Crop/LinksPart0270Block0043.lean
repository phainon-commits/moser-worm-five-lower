import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0043
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0043
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,9835,2,0),[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2381691553273957,4305441243766194)]),((270,9835,3,0),[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2201327071941381,4305441243766194)]),((270,9836,1,0),[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9679095246316069),(-5439393586742557,-4759469388399738),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(1415535406078075,2152720621883097)]),((270,9836,7,0),[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2162892271857490,4305441243766194)]),((270,9837,0,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(9149062643003162,9687242798473936),(-4759469388399738,-4419507289228328),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2311341003638787,4305441243766194)]),((270,9857,1,0),[(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11898673470999344,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(11839963420357033,12806317005360580),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9857,3,0),[(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11898673470999344,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(11839963420357033,12806317005360580),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((270,9864,4,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(0,3537118876014220),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2524872154355141,4305441243766194)]),((270,9870,0,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(9687242798473936,10225422953944710),(-4759469388399738,-4589488338814033),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2194287045003875,4305441243766194)]),((270,9870,1,0),[(0,1179039625338073),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12824436607957358),(-2719696793371279,0),(2311679674330766,4305441243766194)]),((270,9870,3,0),[(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12824464710419032),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9870,5,0),[(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12824436607957358),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((270,9877,5,0),[(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4043735988555785)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L9835S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9835S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9835S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L9835S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9835S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9835S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L9835S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9835S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9835S7O0.localLedger at h
  simp at h
theorem linksP270L9836S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9836S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9836S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L9836S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9836S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9836S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L9837S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9837S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9837S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L9842S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9842S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9842S0O0.localLedger at h
  simp at h
theorem linksP270L9842S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9842S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9842S1O0.localLedger at h
  simp at h
theorem linksP270L9857S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9857S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9857S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L9857S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9857S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9857S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L9864S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9864S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9864S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L9870S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9870S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9870S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L9870S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9870S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9870S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L9870S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9870S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9870S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L9870S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9870S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9870S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L9877S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9877S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9877S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0043
