import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0003
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,320,2,0),[(0,4716158501352293),(113187804032455044,116724922908469264),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(6458161865649291,7203667571837873),(10878787173485113,13598483966856391),(5919981710178516,6458161865649291),(0,2719696793371278),(201500414815780,2152720621883097)]),((382,2125,3,0),[(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10918615567437697,13598483966856391),(8610882487532388,9631795921013633),(8159090380113834,10868420968006817),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]),((382,2163,1,0),[(0,4716158501352293),(129104838974519034,130873398412526144),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,8879972565267775),(10878787173485113,12238635570170752),(8341792409797000,8610882487532388),(0,2719696793371278),(212092881139356,2152720621883097)]),((382,2220,0,0),[(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(7265432098855452,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(482488282190740,2152720621883097)]),((382,2220,1,0),[(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(7265432098855452,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,1359848396685639),(394540547515568,2152720621883097)]),((382,2220,4,0),[(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,2719696793371278),(474728399888796,2152720621883097)]),((382,3654,1,0),[(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(12238635570170752,13598483966856391),(8072702332061613,8610882487532388),(6799241983428195,8159090380113834),(9687242798473936,10225422953944710),(0,2719696793371278),(825217257865217,2152720621883097)]),((382,3654,13,0),[(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(12238635570170752,13598483966856391),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(825223022472740,2152720621883097)]),((382,3654,14,0),[(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(12238635570170752,13598483966856391),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(825228787080263,2152720621883097)]),((382,3670,8,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(0,3537118876014220),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(26620957541372,2152720621883097)]),((382,3671,12,0),[(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8498531728060332),(10878787173485113,12238635570170752),(8626882876288510,9687242798473936),(0,1359848396685639),(1035875472307279,2152720621883097)]),((382,3672,0,0),[(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(12238635570170752,13598483966856391),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(185491379148374,2152720621883097)]),((382,3672,1,0),[(0,1179039625338073),(120262041784483484,122030601222490594),(0,3537118876014220),(12238635570170752,13598483966856391),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(204405777007390,2152720621883097)]),((382,3674,4,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(0,1359848396685639),(81755825619492,2152720621883097)]),((382,3674,5,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10763603109415485),(0,1359848396685639),(115499676331513,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L320S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L320S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L320S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L2125S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L2125S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L2125S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L2163S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L2163S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L2163S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L2220S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L2220S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L2220S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L2220S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L2220S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L2220S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L2220S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L2220S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L2220S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L3654S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3654S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3654S0O0.localLedger at h
  simp at h
theorem linksP382L3654S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3654S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3654S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L3654S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3654S13O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3654S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L3654S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3654S14O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3654S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L3670S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3670S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3670S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L3671S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3671S12O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3671S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L3672S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3672S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3672S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L3672S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3672S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3672S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L3674S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3674S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3674S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L3674S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L3674S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L3674S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0003
