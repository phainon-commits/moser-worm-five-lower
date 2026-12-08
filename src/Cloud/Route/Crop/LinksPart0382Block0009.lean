import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0009
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,4672,4,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,10703040863354429),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]),((382,4672,8,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10573929507509150),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]),((382,4672,11,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,10709472003622314),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]),((382,4672,13,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10421385022082737),(12238635570170752,13598483966856391),(8613877921716545,10763603109415485),(2719696793371278,5439393586742556),(5947633811890,2152720621883097)]),((382,4672,15,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,10383786090089687),(12238635570170752,13598483966856391),(8658756111859306,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]),((382,4672,18,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10699264324850901),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]),((382,4672,20,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,10578568575413312),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]),((382,4672,21,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,9745035871196117),(13598483966856391,14958332363542030),(9308321455042029,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]),((382,4672,22,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10439717915157867),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]),((382,4672,24,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,9337961625773591),(13598483966856391,14958332363542030),(9603159512567019,10763603109415485),(0,2719696793371278),(3107040588682308,4305441243766194)]),((382,4672,25,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,10203729294683653),(13598483966856391,14958332363542030),(8894656101492854,10763603109415485),(0,2719696793371278),(2387910123639430,4305441243766194)]),((382,4672,26,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(11692233102788295,12238635570170752),(8610882487532388,8791899090091008),(13598483966856391,14582013560262789),(10003636885255372,10763603109415485),(2719696793371278,4256943600674908),(2152720621883097,4305441243766194)]),((382,4672,27,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10171887764454233),(13598483966856391,14958332363542030),(8878042502611469,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L4672S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L4672S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L4672S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S11O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L4672S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S13O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L4672S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S15O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L4672S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S18O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L4672S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S20O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L4672S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S21O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L4672S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S22O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L4672S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S23O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S23O0.localLedger at h
  simp at h
theorem linksP382L4672S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S24O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L4672S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S25O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L4672S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S26O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L4672S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S27O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L4672S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4672S28O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4672S28O0.localLedger at h
  simp at h
theorem linksP382L4678S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L4678S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L4678S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0009
