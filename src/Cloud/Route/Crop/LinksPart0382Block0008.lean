import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0008
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,4412,3,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(8898072352026192,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]),((382,4412,10,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(9687242798473936,10762912077088662),(12238635570170752,13598483966856391),(9541314641332086,10763603109415485),(0,1359848396685639),(2152720621883097,3733304667680987)]),((382,4412,12,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(9340724313929004,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]),((382,4412,27,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(9135485551134536,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]),((382,4412,32,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(9687242798473936,10761499027669578),(12238635570170752,13598483966856391),(9415884707966205,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]),((382,4422,0,0),[(0,4716158501352293),(119377762065479929,120262041784483484),(0,3537118876014220),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,1359848396685639),(2549886948125407,4305441243766194)]),((382,4422,2,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(0,3537118876014220),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(10763603109415485,12916323731298582),(0,2719696793371278),(2537820183427816,4305441243766194)]),((382,4439,0,0),[(0,1179039625338073),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(16318180760227669,16998104958570488),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4187939807472307)]),((382,4439,4,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,9687242798473936),(16318180760227669,16998104958570488),(8926906918856409,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]),((382,4439,5,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,9687242798473936),(16318180760227669,16998104958570488),(9261457357607582,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]),((382,4439,6,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(16318180760227669,16998104958570488),(8634818579119907,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]),((382,4439,7,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(16318180760227669,16998104958570488),(8931748468599818,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]),((382,4493,7,0),[(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8610882487532388,9501359426013997),(13598483966856391,14958332363542030),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,3229080932824645)]),((382,4660,1,0),[(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(9618184241499867,10878787173485113),(10763603109415485,11282952453836329),(10878787173485113,11558711371827932),(11839963420357033,12916323731298582),(0,1359848396685639),(3577366990151328,4305441243766194)]),((382,4672,2,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10252327818406593),(12238635570170752,13598483966856391),(8872987662389708,10763603109415485),(0,2719696793371278),(180512919976294,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L4412S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4412S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4412S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L4412S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4412S10O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4412S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L4412S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4412S12O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4412S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L4412S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4412S27O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4412S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L4412S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4412S32O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4412S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L4422S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4422S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4422S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L4422S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4422S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4422S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L4438S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4438S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4438S0O0.localLedger at h
  simp at h
theorem linksP382L4439S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4439S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4439S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L4439S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4439S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4439S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L4439S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4439S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4439S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L4439S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4439S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4439S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L4439S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4439S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4439S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L4493S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4493S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4493S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L4660S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4660S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4660S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L4672S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0008
