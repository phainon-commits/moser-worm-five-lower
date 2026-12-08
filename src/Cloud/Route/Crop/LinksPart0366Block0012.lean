import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0366Block0012
import Cloud.Route.Crop.Target0366
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0366Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((366,9923,3,0),[(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,21222713256085320),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6587037593162065,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((366,9932,1,0),[(15327515129394953,15917034942063990),(153864671106618575,155633230544625685),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6384203392280643),(2719696793371278,4079545190056917),(8476337448664694,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]),((366,9973,1,0),[(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6712970488534331,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]),((366,10041,0,0),[(14148475504056880,16506554754733027),(155633230544625685,159170349420639905),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(8341792409797000,8610882487532388),(-2719696793371279,0),(0,3542177664102906)]),((366,10076,2,0),[(16506554754733027,17685594380071100),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,4843621399236968),(0,3875162291335635),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]),((366,10107,2,0),[(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8189823304258982)]),((366,10107,3,0),[(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8328954268555234)]),((366,10132,0,0),[(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8559025519407054)]),((366,10575,0,0),[(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(2992556924426729,5439393586742556),(7534522176590839,8610882487532388),(0,2067341740435378),(9500081844871703,11558247050706351),(-2719696793371279,0),(0,4305441243766194)]),((366,10613,9,0),[(11790396253380733,14148475504056880),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(10763603109415485,12668128554394344),(-679924198342820,0),(1076360310941548,2152720621883097)]),((366,10632,1,0),[(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,12878053222529099),(-2719696793371279,0),(0,4305441243766194)]),((366,10899,2,0),[(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,13949928668817727),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((366,11004,1,0),[(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(0,10878787173485113),(8610882487532388,9687242798473936),(0,10878787173485113),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,7818008280751095)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0366.rows batchQueries = true := by native_decide
theorem linksP366L9923S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9923S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9923S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP366L9932S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9932S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9932S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP366L9973S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L9973S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L9973S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP366L10041S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L10041S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L10041S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP366L10076S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L10076S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L10076S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP366L10107S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L10107S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L10107S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP366L10107S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L10107S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L10107S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP366L10132S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L10132S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L10132S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP366L10575S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L10575S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L10575S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP366L10613S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L10613S9O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L10613S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP366L10632S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L10632S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L10632S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP366L10899S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L10899S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L10899S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP366L11004S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11004S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11004S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP366L11004S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11004S7O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11004S7O0.localLedger at h
  simp at h
theorem linksP366L11004S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11004S8O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11004S8O0.localLedger at h
  simp at h
theorem linksP366L11004S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L11004S9O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L11004S9O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0366Block0012
