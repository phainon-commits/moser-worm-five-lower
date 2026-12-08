import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0020
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0020
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,10368,2,0),[(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,16879399890240191),(0,2719696793371278),(2152720621883097,4305441243766194)]),((382,10368,5,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,15813239331734711),(0,2719696793371278),(2152720621883097,4305441243766194)]),((382,10368,9,0),[(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,15740391986466128),(0,2719696793371278),(2152720621883097,4305441243766194)]),((382,10368,12,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,15194011676793837),(0,2719696793371278),(2152720621883097,4305441243766194)]),((382,10399,4,0),[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(10763603109415485,12029702594673945),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]),((382,10437,1,0),[(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(10763603109415485,12423029692305915),(0,2719696793371278),(2152720621883097,3229080932824645)]),((382,10442,0,0),[(9432317002704587,14148475504056880),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5919981710178516,6458161865649291),(4079545190056917,5439393586742556),(10763603109415485,12552827036446434),(0,1359848396685639),(2152720621883097,2421810699618484)]),((382,10442,1,0),[(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(10763603109415485,12134492350803602),(0,2719696793371278),(2152720621883097,3229080932824645)]),((382,10442,2,0),[(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(10763603109415485,12240360088540066),(0,2719696793371278),(2152720621883097,3229080932824645)]),((382,10553,5,0),[(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12757678849960919),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]),((382,10611,1,0),[(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,14306579892236272),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]),((382,10612,3,0),[(11790396253380733,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8538298873057984),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]),((382,10612,5,0),[(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7654719287477687),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]),((382,10612,7,0),[(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7654719287477687),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]),((382,10612,9,0),[(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,13861206315006648),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]),((382,10612,10,0),[(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,14069098238413593),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L10368S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10368S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10368S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L10368S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10368S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10368S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L10368S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10368S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10368S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L10368S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10368S12O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10368S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L10399S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10399S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10399S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L10437S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10437S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10437S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L10442S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10442S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10442S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L10442S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10442S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10442S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L10442S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10442S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10442S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L10553S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10553S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10553S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L10611S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10611S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10611S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L10612S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10612S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10612S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L10612S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10612S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10612S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L10612S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10612S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10612S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L10612S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10612S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10612S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP382L10612S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L10612S10O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L10612S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0020
